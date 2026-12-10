#!/bin/bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# Patch the Lean REPL (lake dependency in .lake/packages/REPL) for use with kimina-lean-server.
#
# Patch: flush stdout after each REPL response.
#   The REPL loop does `IO.println` and then loops WITHOUT flushing. On a plain pipe (as
#   opposed to a pseudo-TTY) stdout is fully buffered, so a reader that keeps stdin open
#   (kimina-lean-server) blocks on readline() forever and every check times out
#   ("Request failed after 3 retries").
#
# Idempotent. Rebuild the REPL afterwards:  lake build repl
# Re-run after `lake update` / `lake clean`, which re-fetch the unpatched sources.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

TARGET_FILE=.lake/packages/REPL/REPL/Main.lean
if [ ! -f "$TARGET_FILE" ]; then
  echo "Error: $TARGET_FILE not found. Run 'lake build' (or 'lake update') first." >&2
  exit 1
fi

FLUSH_LINE='  (← IO.getStdout).flush'
BLANK_PRINTLN='  IO.println "" -- easier to parse the output if there are blank lines'

if grep -qF "$FLUSH_LINE" "$TARGET_FILE"; then
  echo "Flush patch already applied."
elif grep -qF "$BLANK_PRINTLN" "$TARGET_FILE"; then
  # Insert the flush line after the blank-line println. Written with awk rather than
  # `sed -i`, whose syntax differs between GNU and BSD/macOS sed.
  tmp="$(mktemp)"
  awk -v anchor="$BLANK_PRINTLN" -v add="$FLUSH_LINE" \
      '{ print } $0 == anchor { print add }' "$TARGET_FILE" > "$tmp"
  mv "$tmp" "$TARGET_FILE"
  grep -qF "$FLUSH_LINE" "$TARGET_FILE" || { echo "Error: flush patch failed." >&2; exit 1; }
  echo "Flush patch applied. Now rebuild: lake build repl"
else
  echo "Error: could not find the line to anchor the flush patch in $TARGET_FILE." >&2
  exit 1
fi
