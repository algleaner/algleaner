-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

import Lean
import Mathlib.Data.List.Sort

open Lean Elab Parser

/-!
This script provides command-line utilities to manipulate Lean source files by
extracting or removing top-level declarations (like `def`, `theorem`, etc.).
It operates in two modes based on the number of arguments provided.
## Mode 1: List Declarations (2 arguments)

This mode extracts and prints specific declarations from a single file.
### Usage
`lake exe list_decls <FILE> <ids_to_include>`

* `<FILE>`: The path to the Lean file to inspect.
* `<ids_to_include>`: A comma-separated list of declaration names to print.
If the list is empty (`""`), all declarations in the file are printed.
### Example
`lake exe list_decls Leanec4/MyTestFile.lean "g0,property"`

## Mode 2: Combine/Diff Declarations (4 arguments)

This mode first prints a file with some declarations removed, and then appends
selected declarations from a second file.
This is useful for tasks like
moving proofs between files.

NB!
In order for the parser to be able to parse FILE2 properly, it is important
that this file includes all relevant import statements, options etc.

### Usage
`lake exe list_decls <FILE1> <ids_to_exclude> <FILE2> <ids_to_include>`

An entry in `<ids_to_exclude>` may be suffixed with `*` to make removal
conditional: the declaration is only removed from FILE1 if FILE2 also declares
it. Without `*`, removal is unconditional.

### Example
`lake exe list_decls Leanec4/MyTestFile.lean "step_forward1" Leanec4/MyTestFile2.lean "g1,step_forward1"`

Conditional removal (keeps `step_forward1` in FILE1 if FILE2 lacks it):
`lake exe list_decls Leanec4/MyTestFile.lean "step_forward1*" Leanec4/MyTestFile2.lean "g1,step_forward1"`
-/

-- Helper: recursively find all declaration names (identifiers in `declId` nodes) in a syntax tree.
partial def findDeclNames (stx : Syntax) : List String :=
  if stx.isOfKind `Lean.Parser.Command.declId then
    -- Found a declId node. Extract the identifier.
    if stx.getNumArgs > 0 && stx[0].isIdent then [stx[0].getId.toString]
    else if stx.isIdent then [stx.getId.toString]
    else []
  else
    -- Recurse into children
    stx.getArgs.toList.bind findDeclNames

-- Recursive function to find declarations and their source ranges.
-- It navigates namespaces and modules but treats commands (like def, mutual) as atomic units.
partial def findDecls (stx : Syntax) : List (String × String.Range) :=
  match stx with
  | Syntax.node _ k args =>
    -- Define "Containers" that we should recurse into to find individual commands.
    let isContainer := k == `Lean.Parser.Module.module ||
                       k == `null || -- Often used for lists of commands
                       k == `Lean.Parser.Command.namespace ||
                       k == `Lean.Parser.Command.section

    if isContainer then
      args.toList.bind findDecls
    else
      -- This node is likely a command (def, lemma, mutual, etc.).
      -- Check if it defines any names.
      let names := findDeclNames stx
      if names.isEmpty then
        -- No names defined here (e.g., 'set_option', 'open', or comments).
        []
      else
        -- It defines names! Treat this entire node as the declaration block.
        -- This correctly handles 'mutual' blocks by associating all defined names
        -- with the range of the whole 'mutual' block.
        match stx.getRange? with
        | some range => names.map (fun n => (n, range))
        | none => []
  | _ => []

def processFile (filePath : System.FilePath) : IO (String × InputContext × Syntax) := do
  let fileContent ← IO.FS.readFile filePath
  let inputCtx := mkInputContext fileContent filePath.toString

  -- 1. Parse the Header (imports)
  let (header, parserState, messages) ← Parser.parseHeader inputCtx

  -- 2. Process the Header (resolve imports)
  let (env, messages) ← Elab.processHeader header {} messages inputCtx

  -- 3. Handle Header Errors with a Fallback
  let env ← if messages.hasErrors then
    IO.eprintln s!"--- Header Errors in {filePath} (Using Fallback Env) ---"
    messages.forM fun msg => msg.toString >>= IO.eprintln
    -- Create a fresh environment with standard Lean syntax
    Lean.importModules #[{ module := `Init }] {}
  else
    pure env

  -- 4. Parse the rest of the file command-by-command
  let mut parserState := parserState
  let mut messages := messages
  let mut commands := #[header]

  let pmctx := { env := env, options := {} }

  repeat
    let (cmdStx, newParserState, newMessages) := Parser.parseCommand inputCtx pmctx parserState messages
    parserState := newParserState
    messages := newMessages
    commands := commands.push cmdStx

    -- Check syntax kind directly
    if cmdStx.isOfKind `Lean.Parser.Command.eoi ||
       cmdStx.isOfKind `Lean.Parser.Command.exit then
      break

  -- 5. Check for parsing errors in the body
  if messages.hasErrors then
    IO.eprintln s!"\n--- Parse Errors in {filePath} ---"
    let errors := messages.toList.filter (fun m => m.severity == MessageSeverity.error)
    errors.forM fun msg => msg.toString >>= IO.eprintln

  -- 6. Construct the full Module Syntax
  let moduleStx := Syntax.node SourceInfo.none `Lean.Parser.Module.module commands

  return (fileContent, inputCtx, moduleStx)

-- Helper function to process a file and print specified declarations.
-- Returns `true` on success and `false` on failure.
-- Names in `idsToInclude` suffixed with `*` are optional: they are extracted if
-- present in the file but silently skipped (without error) if absent.
-- Names without `*` are required: a missing required name is a fatal error.
def printDeclarations (filePath : System.FilePath) (idsToInclude : List String) : IO Bool := do
  try
    let (_, inputCtx, moduleStx) ← processFile filePath
    let allDecls := findDecls moduleStx
    let allFoundNames := allDecls.map (·.1)

    -- An empty list of IDs means "include all".
    let isEmpty := idsToInclude == [""] || idsToInclude.isEmpty

    -- Split into required (no suffix) and optional (* suffix) ids.
    let requiredIds := idsToInclude.filter (fun id => !id.endsWith "*" && !id.isEmpty)
    let optionalIds := idsToInclude.filterMap (fun id =>
      if id.endsWith "*" then some (id.dropRight 1) else none)
    -- The effective set of names to print (required + optional that are present).
    let allNamesToInclude := requiredIds ++ optionalIds

    -- Error only for missing required IDs; optional ones are silently skipped.
    let notFound := requiredIds.filter (fun id => !allFoundNames.contains id)
    if !notFound.isEmpty then
        IO.eprintln s!"Error: The proof is missing the following: {", ".intercalate notFound}"
        return false

    for (name, range) in allDecls do
      if isEmpty || allNamesToInclude.contains name then
        IO.println (inputCtx.fileMap.source.extract range.start range.stop)
        IO.println ""
    return true
  catch e =>
    IO.eprintln s!"\n--- Error processing {filePath}: {e} ---"
    IO.eprintln (← IO.FS.readFile filePath)
    IO.eprintln s!"--- End of file {filePath} ---"
    return false

def main (args : List String) : IO UInt32 := do
  -- Initialize Lean's search path.
  Lean.initSearchPath (← Lean.findSysroot) (← Lean.addSearchPathFromEnv {})

  if args.length == 2 then
    -- Mode 1: List declarations from a single file.
    let filePath := System.FilePath.mk (args.get! 0)
    let idsToInclude := ((args.get! 1).splitOn ",").map (·.trim)
    let success ← printDeclarations filePath idsToInclude
    return if success then 0 else 1
  else if args.length >= 4 then
    -- Mode 2: Diff declarations between two files.
    let file1Path := System.FilePath.mk (args.get! 0)
    let rawIdsToExclude := ((args.get! 1).splitOn ",").map (·.trim)
    let file2Path := System.FilePath.mk (args.get! 2)
    let idsToInclude := ((args.get! 3).splitOn ",").map (·.trim)

    -- Collect FILE2 declaration names upfront (needed for starred conditional excludes).
    let file2DeclNames : List String ←
      try
        let (_, _, moduleStx2) ← processFile file2Path
        pure (findDecls moduleStx2 |>.map (·.1))
      catch _ =>
        pure []

    -- Split exclude list: starred entries are conditional (only remove if FILE2 has them).
    let idsToExclude := rawIdsToExclude.filterMap (fun id =>
      if id.endsWith "*" then
        let name := id.dropRight 1
        if file2DeclNames.contains name then some name else none
      else
        some id)

    -- Part 1+2: Print FILE1 (with exclusions) and insert FILE2 declarations at the
    -- position of the first excluded declaration, so replacement definitions precede
    -- any remaining FILE1 declarations that depend on them.
    try
      let (file1Content, _, moduleStx1) ← processFile file1Path
      let allDecls1 := findDecls moduleStx1
      let declsToExclude := allDecls1.filter (fun (name, _) => idsToExclude.contains name)
      let rangesToExclude := declsToExclude.map (·.2)
      let sortedRanges := rangesToExclude.toArray.qsort (fun r1 r2 => r1.start < r2.start) |>.toList

      match sortedRanges with
      | [] =>
        -- Nothing excluded: print FILE1 as-is, then append FILE2 declarations.
        IO.println file1Content
        let success ← printDeclarations file2Path idsToInclude
        if !success then return (1 : UInt32)
      | firstRange :: _ =>
        -- Print FILE1 up to the first excluded declaration.
        IO.print (file1Content.extract 0 firstRange.start)
        -- Insert FILE2 declarations here so they precede dependent FILE1 declarations.
        let success ← printDeclarations file2Path idsToInclude
        if !success then return (1 : UInt32)
        -- Print the rest of FILE1, skipping all excluded ranges.
        -- foldl starts at firstRange.start so the first range yields an empty gap.
        let (restContent, lastPos) := sortedRanges.foldl (fun (acc, lastPos) range =>
          (acc ++ file1Content.extract lastPos range.start, range.stop)) ("", firstRange.start)
        IO.println (restContent ++ file1Content.extract lastPos file1Content.endPos)
    catch e =>
      IO.eprintln s!"\n--- Error processing proof: {e} ---"
      IO.eprintln (← IO.FS.readFile file1Path)
      return (1 : UInt32)
  else
    IO.eprintln "Error: Invalid number of arguments."
    IO.eprintln "Usage (list decls): lake exe list_decls <FILE> <id1,id2,...>"
    IO.eprintln "Usage (diff decls): lake exe list_decls <FILE1> <exclude_ids> <FILE2> <include_ids>"
    return (1 : UInt32)
  return 0
