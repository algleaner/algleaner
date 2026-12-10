-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-
  PROBLEM CARD — fibre_network.

  WRITTEN BY A LANGUAGE MODEL FROM AN ENGLISH DESCRIPTION, with ./write_card.sh (2026-12-09;
  description: fibre_network.txt; model: claude-opus-5-5; run: local-20261209-230840-td1f1clx).

  READ THIS CARD BEFORE YOU USE IT. Lean has checked that the definitions below are well-typed,
  that the five `problem_*` theorems hold for them, and that the card compiles in the preamble of
  pipeline_optimisation_v2.lean. Lean has NOT checked, and cannot check, that the definitions say
  what the English description meant. Every runtime bound proved with this card holds for the
  problem as defined here. Compare the description in @problem_facts with the five definitions
  in @problem_binding; the model's own account of its choices is quoted at the end of this
  comment.

  Sections, as in every card: @problem_imports and @problem_binding are Lean, compiled into the
  preamble of every stage; @problem_facts is the text the algorithm-designing model is given.
  ⚠ The driver replaces the upper-case strings NEXT and PREV in prompts by generation numbers.

  ── The model's formalisation rationale (Stage P0), verbatim; prose, checked by nobody ──

  # Stage P0: Formalisation of the fibre-network (minimum spanning tree) problem

  ## How this differs from the failed attempt

  The failed attempt had a village count `m` as a field, endpoints of type `Fin m`, and counted
  groups with `SimpleGraph.fromRel` / `ConnectedComponent`. That needs a dependent field type,
  quotient cardinalities, and `Fintype` instances on `ConnectedComponent` to evaluate even the
  witness. This attempt avoids all three:

  * Villages are natural-number labels, so there is no `m` and no dependent type.
  * Reachability is a plain `Relation.ReflTransGen`.
  * The number of groups is the `Finset.card` of the set of villages that carry the SMALLEST
    label in their own group. Each group has exactly one such village.

  ## A. The instance (`ProblemIndex n`)

  `ProblemIndex n` is a structure with three fields, none depending on anything but `n`:

  | field  | Lean type     | meaning                                   |
  |--------|---------------|-------------------------------------------|
  | `u`    | `Fin n → ℕ`   | label of one end-village of route `i`     |
  | `v`    | `Fin n → ℕ`   | label of the other end-village of route `i` |
  | `cost` | `Fin n → ℝ`   | laying cost of route `i`                  |

  Several routes may join the same pair of villages, because `u` and `v` are arbitrary
  functions. Village labels carry no meaning, so any relabelling is the same instance.

  **The village set is `E z := image u univ ∪ image v univ`, the villages that end some route.**
  The English text never names villages that lie on no route. Under the promises such villages
  cannot exist: if all routes are laid, every village is connected to some other village (there
  are at least two). So every village is an endpoint of some route, and taking E z as the village
  set loses nothing (see also F, clause 3).

  **Derived notions, written inline since only five top-level names survive.** For a plan
  `x : Bitstring n`:

  * Adjacency of two villages:
    `adj_x a b :≡ ∃ i, getBit x i = true ∧ ((z.u i = a ∧ z.v i = b) ∨ (z.u i = b ∧ z.v i = a))`.
    It is symmetric by construction.
  * Reachability: `R_x := Relation.ReflTransGen adj_x`. It is an equivalence relation on ℕ.
    "A signal can travel along laid routes, possibly through other villages."
  * Number of groups:
    `k_z(x) := ((E z).filter (fun a => ∀ b, R_x a b → a ≤ b)).card`.
    A group is a finite nonempty set of naturals, so it has exactly one least element, and the
    count of "least in own group" villages equals the number of groups. A village's group stays
    inside `E z`, since every step of `adj_x` lands on an endpoint.
  * Cost of the laid routes: `w_z(x) := ∑ i, bool_to_real (getBit x i) * z.cost i`.
  * Cost of all routes: `W_z := ∑ i, z.cost i`.

  ## B. The admissible set (`problemInstanceSet n`)

  The English text states four promises. All four are kept, and nothing else is added.

  1. **Each route joins two different villages:** `∀ i, z.u i ≠ z.v i`.
     Since n ≥ 1, this also gives "at least two villages", because `u 0 ≠ v 0` both lie in `E z`.
  2. **Costs are positive:** `∀ i, 0 < z.cost i`.
  3. **Laying all routes connects everything:**
     `∀ a ∈ E z, ∀ b ∈ E z, R_{all_ones_bitstring n} a b`.
     The relation is written out inline. It is equivalent to `k_z(all_ones) = 1`, but the
     reachability form is the one the proofs use directly.
  4. **At least two villages** follows from promise 1, so it needs no separate conjunct (see F).

  ## C. The objective (`problemF n z x`)

  **Meaning of a bitstring.** Bit `i` is `true` iff route `i` is laid. Every bitstring is a plan,
  so there are no infeasible strings and no penalty is needed.

  **Formula.**

    `problemF n z x := -((1 + W_z) * (k_z(x) : ℝ) + w_z(x))`

  **Negation.** The English text minimises the pair (groups, cost) lexicographically. The
  pipeline maximises, so the expression is negated. Larger F means a better plan.

  **Why this encodes "fewer groups is always better".** Laid costs satisfy `0 ≤ w_z(x) ≤ W_z`.
  Suppose `k(x) < k(y)`, so `k(x) ≤ k(y) - 1`. Then

    (1+W)k(x) + w(x) ≤ (1+W)k(y) - (1+W) + W < (1+W)k(y) ≤ (1+W)k(y) + w(y),

  so `F x > F y` whatever the costs. When `k(x) = k(y)`, F compares `-w`, so the cheaper plan
  wins. Hence F induces exactly the district's total preorder: equal score iff equal groups and
  equal cost.

  I use multiplication by `(1+W)` rather than division by it. This keeps the objective
  polynomial in its parts, which suits `nlinarith`.

  ## D. The witness (`problemWitness n`)

  * Every route joins villages 0 and 1: `u i = 0`, `v i = 1`.
  * Costs: `cost i = if i = 0 then 1 else 2`, where `0 : Fin n` exists since n ≥ 1.

  **Admissibility.**

  * `0 ≠ 1`.
  * Every cost is positive.
  * `E = {0, 1}`.
  * Route 0 is laid in `all_ones`, so `R 0 1` holds by one `ReflTransGen.single` step, and `R 1 0`
    holds by symmetry. Reflexive pairs are `refl`.

  **Shared lemma (only two villages).**

  * If no bit of x is set, `adj_x` is empty, so `R_x` is equality and `k = 2`.
  * If some bit is set, `R_x 1 0`, so village 1 is not least in its group, while 0 is. Hence
    `k = 1`.

  **Values.** Here `W = 1 + 2(n-1) = 2n - 1`. Write `e_j` for the plan that lays only route j.

  | plan | value | when |
  |---|---|---|
  | `all_zeros` | `-2·2n = -4n` | always |
  | `e₀` | `-2n - 1` | always; the unique optimum |
  | `e₁` | `-2n - 2` | n ≥ 2; strictly intermediate, since -4n < -2n-2 < -2n-1 iff n > 1 |

  ## E. Where the optimum sits

  An optimal plan for instance z satisfies two conditions:

  1. **It connects everything:** `k_z(x) = 1`. Such a plan exists by promise 3, and any plan
     with `k = 1` beats every plan with `k ≥ 2`.
  2. **It is cheapest among connected plans.**

  Because costs are positive, an optimal plan contains no cycle: dropping one route of a cycle
  keeps `k = 1` and lowers the cost. So the optimal plans are exactly the minimum-cost spanning
  trees of the survey multigraph on `E z`.

  The optimum is instance-dependent. On the witness, `e₀` is the unique optimum. On the witness
  with costs of routes 0 and 1 swapped, `e₁` is the unique optimum.

  ## F. Faithfulness, clause by clause

  1. *"n possible cable routes"* → the index `Fin n` in A, and bit i of x in C.
  2. *"Each route runs between two different villages"* → `u`, `v` in A, and B.1.
  3. *"each has a laying cost, which is a positive amount of money"* → `cost` in A, and B.2.
     Costs are real-valued; no integrality is implied by the text.
  4. *"Several routes may run between the same pair"* → no injectivity condition on (u, v) in B.
     The witness itself uses parallel routes.
  5. *"villages, routes and costs … differ from district to district"* → all of it is instance
     data in A. That includes the number of villages, which is `|E z|`.
  6. *"at least two villages"* → implied by B.1, since `u 0 ≠ v 0`.
  7. *"if all n routes were laid, a signal could travel from every village to every other"* →
     B.3.
  8. *"A plan says, for each of the n routes, whether it is laid"* → the meaning of x in C.
  9. *"two villages belong to the same group if a signal can travel … possibly through other
     villages"* → `R_x`, the reflexive-transitive closure of `adj_x`.
  10. *"A plan therefore splits the villages into … groups"* → `k_z(x)`, counted via least-label
      representatives.
  11. *"fewer separate groups is always better"* → the `(1+W)` factor and the inequality in C.
  12. *"same number of groups … cost less in total is better"* → the `-w_z(x)` term in C.
  13. *"find a best plan: … single group and … smallest total cost"* → maximising F (see E).
  14. *"search … without access to the survey … told a score"* → the black-box setting. Instance
      z is hidden and only F z x is observed.

  **Village-set clause.** Villages that are not endpoints of any route appear nowhere in the
  formalisation. As argued in A, promises 6 and 7 rule such villages out, so nothing is dropped.

  **Ambiguities.**

  * *"a score that reflects the comparison"* does not fix the numbers. I read it as "any score
    whose order is exactly the stated order", and F has exactly that order.
  * Real-valued versus integer costs: I took ℝ. This is the more general reading and costs
    nothing in provability.

  ## G. Non-triviality

  **F is non-constant on every admissible instance.**

  * Under `all_zeros`, `adj` is empty and `R` is equality, so `k = |E z| ≥ 2` (by B.1), and
    `F ≤ -2(1+W)`.
  * Under `all_ones`, `k = 1` by B.3. The least element of `E z` is the only representative,
    since every other endpoint reaches it. So `F = -(1+W) - W`.
  * `-(1+W) - W > -2(1+W)`, which reduces to `-W > -2 - W`.

  **No universal optimum, for n ≥ 2.** Compare the witness with its mirror, which has costs 1
  on route 1 and 2 elsewhere. Suppose x is optimal for both.

  * Optimal for the witness gives `F(x) ≥ F(e₀)`. That forces `k(x) = 1` and `w(x) ≤ 1`, so no
    route other than 0 is laid.
  * Optimal for the mirror likewise forces route 0 unlaid.
  * Then x = `all_zeros`, which has `k = 2`. Contradiction.

  **Caveat: this obligation is false at n = 1, and the English problem itself causes it.** With
  one route, admissibility forces exactly two villages joined by that route, so `all_ones` is
  optimal for every instance. The "no universal optimum" and "witness intermediate" obligations
  must therefore carry the hypothesis `2 ≤ n`. This is not a weakening of the formalisation.

  **Two instances differ somewhere.** Take the witness and the same graph with all costs 2. At
  `all_zeros` both have `k = 2`, and F equals `-4n` and `-2(1+2n)` respectively. These differ
  for all n ≥ 1.

  **The objective is not a function of onemax.** On the witness, `onemax e₀ = onemax e₁ = 1`,
  but `F e₀ ≠ F e₁` for n ≥ 2.

  ## H. Provability check (the five Stage-P2 theorems)

  1. **Non-constant.** For `all_zeros`:
     * `ReflTransGen` of an empty relation is `Eq`, by induction on `ReflTransGen`.
     * So the filter is all of `E z`, and its card is at least 2 since `u 0 ≠ v 0`.

     For `all_ones`:
     * Use B.3 plus `Finset.min'` of `E z`. The filter is the singleton containing it.

     Then finish by `nlinarith` or `linarith`, using `W > 0` from `Finset.sum_pos`.
  2. **No universal optimum (n ≥ 2).** Use the witness/mirror argument above. The bound
     "w ≤ 1 forces only route 0" comes from `Finset.single_le_sum` with cost 2 on any laid
     route i ≠ 0. The value of k comes from the shared two-village lemma.
  3. **Instances differ.** Evaluate both at `all_zeros` using the shared lemma. The cost sums are
     computed with `Finset.sum_ite_eq'` / `Finset.card_univ`.
  4. **Witness intermediate (n ≥ 2).** Use the values in D via the shared lemma. Indices 0 and 1
     of `Fin n` are built from `n ≥ 2`.
  5. **Not onemax.** Use `e₀` and `e₁` on the witness, with `onemax` equal to 1 for both via
     `getBit_ofFn`.

  **Known later cost (Stage 10f).** Bit-flip facts will need monotonicity of `R_x` in x, via
  `Relation.ReflTransGen.mono`:

  * Laying a route never increases k.
  * Laying a route decreases k by exactly one iff its endpoints were in different groups.

  These are intrinsic to the MST problem. The representative-count form makes them statements
  about a `Finset.filter` over a fixed finset `E z`. That is simpler than reasoning about
  quotient-type cardinalities.

  **Measurability:** `fun _ _ _ => trivial`.
-/

-- @problem_imports
import Leanec4.Common
import Leanec4.Mutation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic

-- @problem_binding
-- Generic facts about `Bitstring n` and `onemax` (the same in every card from the writer).
/-- A bitstring with some bit false has at most `n - 1` ones. -/
lemma onemax_le_sub_one_of_getBit_false {n : PNat} (x : Bitstring n) (v : Fin n)
    (hv : getBit x v = false) : onemax x ≤ (n : ℝ) - 1 := by
  unfold onemax
  have h1 : ∀ i : Fin n, bool_to_real (getBit x i) ≤ 1 := by
    intro i; cases getBit x i <;> simp [bool_to_real]
  have hcard : ((Finset.univ.erase v).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
      Nat.cast_pred n.pos]
  calc ∑ i : Fin n, bool_to_real (getBit x i)
      = ∑ i ∈ Finset.univ.erase v, bool_to_real (getBit x i) + bool_to_real (getBit x v) := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    _ ≤ ∑ _i ∈ Finset.univ.erase v, (1 : ℝ) + 0 := by
        apply _root_.add_le_add (Finset.sum_le_sum fun i _ => h1 i)
        simp [hv, bool_to_real]
    _ = (n : ℝ) - 1 := by simp [hcard]

/-- `onemax x = 0` exactly for the all-zeros string. -/
lemma onemax_eq_zero_iff {n : PNat} (x : Bitstring n) :
    onemax x = 0 ↔ x = all_zeros_bitstring n := by
  constructor
  · intro h
    apply (bitstring_ext_iff x _).mp
    intro i
    rw [getBit_all_zeros]
    by_contra hi
    have hi' : getBit x i = true := by simpa using hi
    have : (1 : ℝ) ≤ onemax x := by
      unfold onemax
      calc (1 : ℝ) = bool_to_real (getBit x i) := by simp [hi', bool_to_real]
        _ ≤ ∑ j : Fin n, bool_to_real (getBit x j) :=
          Finset.single_le_sum (fun j _ => bool_to_real_nonneg (getBit x j)) (Finset.mem_univ i)
    linarith
  · rintro rfl; exact onemax_all_zeros n

/-- Splitting `onemax` at one position: the other positions are unchanged by `flipBit`. -/
lemma onemax_flipBit_split {n : PNat} (x : Bitstring n) (i : Fin n) :
    onemax (flipBit x i) - onemax x
      = bool_to_real (!getBit x i) - bool_to_real (getBit x i) := by
  unfold onemax
  have h1 := Finset.sum_erase_add Finset.univ
    (fun j => bool_to_real (getBit (flipBit x i) j)) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add Finset.univ
    (fun j => bool_to_real (getBit x j)) (Finset.mem_univ i)
  have hsum : ∑ j ∈ Finset.univ.erase i, bool_to_real (getBit (flipBit x i) j)
      = ∑ j ∈ Finset.univ.erase i, bool_to_real (getBit x j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_erase] at hj
    rw [getBit_flipBit_ne x i j (Ne.symm hj.1)]
  rw [← h1, ← h2]
  simp only [hsum, getBit_flipBit_same]
  ring

/-- Flipping a `false` bit adds one to `onemax`. -/
lemma onemax_flipBit_of_false {n : PNat} (x : Bitstring n) (i : Fin n)
    (h : getBit x i = false) : onemax (flipBit x i) = onemax x + 1 := by
  have := onemax_flipBit_split x i
  rw [h] at this
  simp [bool_to_real] at this
  linarith

/-- Flipping a `true` bit subtracts one from `onemax`. -/
lemma onemax_flipBit_of_true {n : PNat} (x : Bitstring n) (i : Fin n)
    (h : getBit x i = true) : onemax (flipBit x i) = onemax x - 1 := by
  have := onemax_flipBit_split x i
  rw [h] at this
  simp [bool_to_real] at this
  linarith

-- The problem: five definitions written by the model (Stage P1).
def ProblemIndex (n : PNat) : Type := (Fin n → ℕ) × (Fin n → ℕ) × (Fin n → ℝ)

def problemInstanceSet (n : PNat) : Set (ProblemIndex n) :=
  { z | (∀ i, z.1 i ≠ z.2.1 i) ∧ (∀ i, 0 < z.2.2 i) ∧
      ∀ a ∈ Finset.image z.1 Finset.univ ∪ Finset.image z.2.1 Finset.univ,
      ∀ b ∈ Finset.image z.1 Finset.univ ∪ Finset.image z.2.1 Finset.univ,
        Relation.ReflTransGen (fun c d : ℕ => ∃ i, getBit (all_ones_bitstring n) i = true ∧
          ((z.1 i = c ∧ z.2.1 i = d) ∨ (z.1 i = d ∧ z.2.1 i = c))) a b }

noncomputable def problemF (n : PNat) (z : ProblemIndex n) (x : Bitstring n) : ℝ :=
  let adj : ℕ → ℕ → Prop := fun c d => ∃ i, getBit x i = true ∧
    ((z.1 i = c ∧ z.2.1 i = d) ∨ (z.1 i = d ∧ z.2.1 i = c))
  let E : Finset ℕ := Finset.image z.1 Finset.univ ∪ Finset.image z.2.1 Finset.univ
  let k : ℕ := (E.filter (fun a => ∀ b, Relation.ReflTransGen adj a b → a ≤ b)).card
  let w : ℝ := ∑ i, bool_to_real (getBit x i) * z.2.2 i
  let W : ℝ := (∑ i, z.2.2 i);
  (-((1 + W) * (k : ℝ) + w))

noncomputable abbrev problemClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := ProblemIndex n
  Instances := problemInstanceSet n
  nonempty := ⟨(((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)),
      (fun (i : Fin n) => if i.val = 0 then (1 : ℝ) else 2)) : ProblemIndex n), by
    refine Set.mem_setOf.mpr ⟨fun _ => by simp, fun i => ?_, ?_⟩
    · show (0 : ℝ) < (if i.val = 0 then (1 : ℝ) else 2)
      split_ifs <;> norm_num
    · intro a ha b hb
      have key : ∀ c ∈ (Finset.image (fun _ : Fin n => (0 : ℕ)) Finset.univ ∪
          Finset.image (fun _ : Fin n => (1 : ℕ)) Finset.univ), c = 0 ∨ c = 1 := by
        intro c hc
        rcases Finset.mem_union.mp hc with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
        · left; rfl
        · right; rfl
      have i0 : Fin n := ⟨0, n.pos⟩
      rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inr ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.refl⟩
  F := fun z x => problemF n z.val x
  measurable := fun _ _ _ => trivial

noncomputable def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨(((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)),
      (fun (i : Fin n) => if i.val = 0 then (1 : ℝ) else 2)) : ProblemIndex n), by
    refine Set.mem_setOf.mpr ⟨fun _ => by simp, fun i => ?_, ?_⟩
    · show (0 : ℝ) < (if i.val = 0 then (1 : ℝ) else 2)
      split_ifs <;> norm_num
    · intro a ha b hb
      have key : ∀ c ∈ (Finset.image (fun _ : Fin n => (0 : ℕ)) Finset.univ ∪
          Finset.image (fun _ : Fin n => (1 : ℕ)) Finset.univ), c = 0 ∨ c = 1 := by
        intro c hc
        rcases Finset.mem_union.mp hc with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
        · left; rfl
        · right; rfl
      have i0 : Fin n := ⟨0, n.pos⟩
      rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inr ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.refl⟩

-- Facts about the problem, proved by the model (Stage P2). Their statements are fixed by the
-- writer; see @problem_facts.
theorem problem_F_nonconstant (n : PNat) (hn : 2 ≤ n) :
    ∀ z : (problemClass n).Instances, ∃ x y : Bitstring n,
      (problemClass n).F z x ≠ (problemClass n).F z y := by
  have rtg_empty : ∀ (r : ℕ → ℕ → Prop), (∀ p q, ¬ r p q) →
      ∀ a b, Relation.ReflTransGen r a b → a = b := by
    intro r hr a b h
    induction h with
    | refl => rfl
    | tail _ hbc _ => exact absurd hbc (hr _ _)
  have hF0 : ∀ z : ProblemIndex n, problemF n z (all_zeros_bitstring n) =
      -((1 + ∑ i, z.2.2 i) *
        ((Finset.image z.1 Finset.univ ∪ Finset.image z.2.1 Finset.univ).card : ℝ)) := by
    intro z
    simp only [problemF]
    rw [Finset.filter_true_of_mem]
    · simp [getBit_all_zeros, bool_to_real]
    · intro a _ b hb
      refine le_of_eq (rtg_empty _ ?_ _ _ hb)
      intro p q h
      obtain ⟨i, hi, _⟩ := h
      simp [getBit_all_zeros] at hi
  have hF : ∀ (z : ProblemIndex n) (x : Bitstring n), ∃ k : ℕ,
      k ≤ (Finset.image z.1 Finset.univ ∪ Finset.image z.2.1 Finset.univ).card ∧
      problemF n z x = -((1 + ∑ i, z.2.2 i) * (k : ℝ) +
        ∑ i, bool_to_real (getBit x i) * z.2.2 i) := by
    intro z x
    simp only [problemF]
    refine ⟨_, ?_, rfl⟩
    exact Finset.card_filter_le _ _
  intro z
  have hz : z.val ∈ problemInstanceSet n := z.2
  simp only [problemInstanceSet, Set.mem_setOf_eq] at hz
  obtain ⟨-, hpos, -⟩ := hz
  have hW : 0 < ∑ i, z.val.2.2 i :=
    Finset.sum_pos (fun i _ => hpos i) ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩
  refine ⟨all_zeros_bitstring n, all_ones_bitstring n, ?_⟩
  show problemF n z.val (all_zeros_bitstring n) ≠ problemF n z.val (all_ones_bitstring n)
  obtain ⟨k, hk, hk'⟩ := hF z.val (all_ones_bitstring n)
  have hw1 : ∑ i, bool_to_real (getBit (all_ones_bitstring n) i) * z.val.2.2 i
      = ∑ i, z.val.2.2 i := by
    simp [getBit_all_ones, bool_to_real]
  rw [hF0, hk', hw1]
  intro h
  rcases Nat.lt_or_ge k
      (Finset.image z.val.1 Finset.univ ∪ Finset.image z.val.2.1 Finset.univ).card with hlt | hge
  · have hlt' : k + 1 ≤
        (Finset.image z.val.1 Finset.univ ∪ Finset.image z.val.2.1 Finset.univ).card := hlt
    have h1 : (k : ℝ) + 1 ≤
        ((Finset.image z.val.1 Finset.univ ∪ Finset.image z.val.2.1 Finset.univ).card : ℝ) := by
      exact_mod_cast hlt'
    nlinarith [mul_nonneg hW.le (sub_nonneg.mpr h1)]
  · have h1 : (k : ℝ) =
        ((Finset.image z.val.1 Finset.univ ∪ Finset.image z.val.2.1 Finset.univ).card : ℝ) := by
      exact_mod_cast le_antisymm hk hge
    rw [← h1] at h
    linarith

theorem problem_no_constant_optimum (n : PNat) (hn : 2 ≤ n) :
    ∀ x : Bitstring n, ∃ z : (problemClass n).Instances,
      ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) := by
  have h2 : 2 ≤ (n : ℕ) := by
    first
    | exact_mod_cast hn
    | exact (PNat.coe_le_coe 2 n).mpr hn
  have rtg_empty : ∀ (r : ℕ → ℕ → Prop), (∀ p q, ¬ r p q) →
      ∀ a b, Relation.ReflTransGen r a b → a = b := by
    intro r hr a b h
    induction h with
    | refl => rfl
    | tail _ hbc _ => exact absurd hbc (hr _ _)
  have mem : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) →
      (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) : ProblemIndex n)
        ∈ problemInstanceSet n := by
    intro c hc
    refine Set.mem_setOf.mpr ⟨fun _ => by simp, hc, ?_⟩
    intro a ha b hb
    have key : ∀ e ∈ (Finset.image (fun _ : Fin n => (0 : ℕ)) Finset.univ ∪
        Finset.image (fun _ : Fin n => (1 : ℕ)) Finset.univ), e = 0 ∨ e = 1 := by
      intro e he
      rcases Finset.mem_union.mp he with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
      · left; rfl
      · right; rfl
    have i0 : Fin n := ⟨0, n.pos⟩
    rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inr ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.refl
  have hZ : ∀ (c : Fin n → ℝ) (x : Bitstring n), (∀ i, getBit x i = false) →
      problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) : ProblemIndex n) x
        = -((1 + ∑ i, c i) * 2) := by
    intro c x hx0
    simp only [problemF]
    rw [Finset.card_eq_two.mpr ⟨(0 : ℕ), 1, (zero_ne_one : (0 : ℕ) ≠ 1), ?_⟩]
    · simp [hx0, bool_to_real]
    · ext a
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, -⟩
        rcases Finset.mem_union.mp ha with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · refine ⟨Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨0, n.pos⟩, Finset.mem_univ _, rfl⟩),
            fun b hb => le_of_eq (rtg_empty _ ?_ _ _ hb)⟩
          intro p q h
          obtain ⟨i, hi, _⟩ := h
          simp [hx0] at hi
        · refine ⟨Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨0, n.pos⟩, Finset.mem_univ _, rfl⟩),
            fun b hb => le_of_eq (rtg_empty _ ?_ _ _ hb)⟩
          intro p q h
          obtain ⟨i, hi, _⟩ := h
          simp [hx0] at hi
  have hOne : ∀ (c : Fin n → ℝ) (x : Bitstring n), (∃ i, getBit x i = true) →
      problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) : ProblemIndex n) x
        = -((1 + ∑ i, c i) + ∑ i, bool_to_real (getBit x i) * c i) := by
    rintro c x ⟨i, hi⟩
    simp only [problemF]
    rw [Finset.card_eq_one.mpr ⟨(0 : ℕ), ?_⟩]
    · simp
    · ext a
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hmin⟩
        rcases Finset.mem_union.mp ha with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
        · rfl
        · exact absurd (hmin 0 (Relation.ReflTransGen.single ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩))
            (by norm_num)
      · rintro rfl
        exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
          fun b _ => Nat.zero_le b⟩
  have bnn : ∀ b : Bool, 0 ≤ bool_to_real b := by
    intro b; cases b <;> simp [bool_to_real]
  intro x
  by_cases hx : ∃ i, getBit x i = true
  · obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases h0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => absurd (congrArg Fin.val h)
          (by show (1 : ℕ) ≠ i.val; omega)⟩
      · exact ⟨⟨0, by omega⟩, fun h => absurd (congrArg Fin.val h)
          (by show (0 : ℕ) ≠ i.val; omega)⟩
    obtain ⟨c, hcj, hcne, hcpos⟩ : ∃ c : Fin n → ℝ, c j = 1 ∧ (∀ l, l ≠ j → c l = 2) ∧
        ∀ l, 0 < c l :=
      ⟨fun l => if l = j then 1 else 2, by simp, fun l hl => by simp [hl],
        fun l => by by_cases h : l = j <;> norm_num [h]⟩
    obtain ⟨y, hy1, hy2⟩ : ∃ y : Bitstring n, getBit y j = true ∧
        ∀ l, l ≠ j → getBit y l = false :=
      ⟨bitstring_ofFn (fun l => decide (l = j)), by simp [getBit_ofFn],
        fun l hl => by simp [getBit_ofFn, hl]⟩
    have hwy : ∑ l, bool_to_real (getBit y l) * c l = 1 := by
      rw [Finset.sum_eq_single j]
      · rw [hy1, hcj]; simp [bool_to_real]
      · intro l _ hl; rw [hy2 l hl]; simp [bool_to_real]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hwx : 2 ≤ ∑ l, bool_to_real (getBit x l) * c l := by
      have h1 : bool_to_real (getBit x i) * c i ≤ ∑ l, bool_to_real (getBit x l) * c l :=
        Finset.single_le_sum (f := fun l => bool_to_real (getBit x l) * c l)
          (fun l _ => mul_nonneg (bnn _) (hcpos l).le) (Finset.mem_univ i)
      have h2' : bool_to_real (getBit x i) * c i = 2 := by
        rw [hi, hcne i (Ne.symm hji)]; simp [bool_to_real]
      linarith
    refine ⟨⟨(((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) : ProblemIndex n),
      mem c hcpos⟩, ?_⟩
    intro hall
    have h' : problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) :
          ProblemIndex n) y
        ≤ problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) :
          ProblemIndex n) x := hall y
    rw [hOne c y ⟨j, hy1⟩, hOne c x ⟨i, hi⟩, hwy] at h'
    linarith
  · have hx0 : ∀ l, getBit x l = false := by
      intro l
      by_contra hl
      exact hx ⟨l, by simpa using hl⟩
    obtain ⟨c, hcpos⟩ : ∃ c : Fin n → ℝ, ∀ l, 0 < c l := ⟨fun _ => 1, fun _ => one_pos⟩
    refine ⟨⟨(((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) : ProblemIndex n),
      mem c hcpos⟩, ?_⟩
    intro hall
    have h' : problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) :
          ProblemIndex n) (all_ones_bitstring n)
        ≤ problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) :
          ProblemIndex n) x := hall (all_ones_bitstring n)
    have hw : ∑ l, bool_to_real (getBit (all_ones_bitstring n) l) * c l = ∑ l, c l := by
      simp [getBit_all_ones, bool_to_real]
    rw [hOne c (all_ones_bitstring n) ⟨⟨0, n.pos⟩, getBit_all_ones n _⟩, hZ c x hx0, hw] at h'
    linarith

theorem problem_instances_differ (n : PNat) (hn : 2 ≤ n) :
    ∃ (z₁ z₂ : (problemClass n).Instances) (x : Bitstring n),
      (problemClass n).F z₁ x ≠ (problemClass n).F z₂ x := by
  have rtg_empty : ∀ (r : ℕ → ℕ → Prop), (∀ p q, ¬ r p q) →
      ∀ a b, Relation.ReflTransGen r a b → a = b := by
    intro r hr a b h
    induction h with
    | refl => rfl
    | tail _ hbc _ => exact absurd hbc (hr _ _)
  have mem : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) →
      (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) : ProblemIndex n)
        ∈ problemInstanceSet n := by
    intro c hc
    refine Set.mem_setOf.mpr ⟨fun _ => by simp, hc, ?_⟩
    intro a ha b hb
    have key : ∀ e ∈ (Finset.image (fun _ : Fin n => (0 : ℕ)) Finset.univ ∪
        Finset.image (fun _ : Fin n => (1 : ℕ)) Finset.univ), e = 0 ∨ e = 1 := by
      intro e he
      rcases Finset.mem_union.mp he with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
      · left; rfl
      · right; rfl
    have i0 : Fin n := ⟨0, n.pos⟩
    rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inr ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.refl
  have hZ : ∀ (c : Fin n → ℝ) (x : Bitstring n), (∀ i, getBit x i = false) →
      problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) : ProblemIndex n) x
        = -((1 + ∑ i, c i) * 2) := by
    intro c x hx0
    simp only [problemF]
    rw [Finset.card_eq_two.mpr ⟨(0 : ℕ), 1, (zero_ne_one : (0 : ℕ) ≠ 1), ?_⟩]
    · simp [hx0, bool_to_real]
    · ext a
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, -⟩
        rcases Finset.mem_union.mp ha with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · refine ⟨Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨0, n.pos⟩, Finset.mem_univ _, rfl⟩),
            fun b hb => le_of_eq (rtg_empty _ ?_ _ _ hb)⟩
          intro p q h
          obtain ⟨i, hi, _⟩ := h
          simp [hx0] at hi
        · refine ⟨Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨0, n.pos⟩, Finset.mem_univ _, rfl⟩),
            fun b hb => le_of_eq (rtg_empty _ ?_ _ _ hb)⟩
          intro p q h
          obtain ⟨i, hi, _⟩ := h
          simp [hx0] at hi
  obtain ⟨c₁, c₂, h1pos, h2pos, hlt⟩ : ∃ c₁ c₂ : Fin n → ℝ, (∀ l, 0 < c₁ l) ∧
      (∀ l, 0 < c₂ l) ∧ ∑ l, c₁ l < ∑ l, c₂ l :=
    ⟨fun _ => 1, fun _ => 2, fun _ => one_pos, fun _ => two_pos,
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩ (fun _ _ => by norm_num)⟩
  refine ⟨⟨(((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c₁) : ProblemIndex n),
      mem c₁ h1pos⟩,
    ⟨(((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c₂) : ProblemIndex n),
      mem c₂ h2pos⟩,
    all_zeros_bitstring n, ?_⟩
  intro h
  have h' : problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c₁) :
        ProblemIndex n) (all_zeros_bitstring n)
      = problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c₂) :
        ProblemIndex n) (all_zeros_bitstring n) := h
  rw [hZ c₁ (all_zeros_bitstring n) (fun i => getBit_all_zeros n i),
    hZ c₂ (all_zeros_bitstring n) (fun i => getBit_all_zeros n i)] at h'
  linarith

theorem problem_optimum_exists (n : PNat) :
    ∀ z : (problemClass n).Instances, ∃ x : Bitstring n,
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x := by
  intro z
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image (Finset.univ : Finset (Bitstring n))
    (fun x => (problemClass n).F z x) ⟨all_zeros_bitstring n, Finset.mem_univ _⟩
  exact ⟨x, fun y => hx y (Finset.mem_univ _)⟩

theorem problem_witness_intermediate (n : PNat) (hn : 2 ≤ n) :
    ∃ x : Bitstring n,
      (∃ y : Bitstring n, (problemClass n).F (problemWitness n) x
          < (problemClass n).F (problemWitness n) y) ∧
      (∃ y : Bitstring n, (problemClass n).F (problemWitness n) y
          < (problemClass n).F (problemWitness n) x) := by
  have h2 : 2 ≤ (n : ℕ) := by
    first
    | exact_mod_cast hn
    | exact (PNat.coe_le_coe 2 n).mpr hn
  have h1n : 1 < (n : ℕ) := by omega
  have rtg_empty : ∀ (r : ℕ → ℕ → Prop), (∀ p q, ¬ r p q) →
      ∀ a b, Relation.ReflTransGen r a b → a = b := by
    intro r hr a b h
    induction h with
    | refl => rfl
    | tail _ hbc _ => exact absurd hbc (hr _ _)
  have hZ : ∀ (c : Fin n → ℝ) (x : Bitstring n), (∀ i, getBit x i = false) →
      problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) : ProblemIndex n) x
        = -((1 + ∑ i, c i) * 2) := by
    intro c x hx0
    simp only [problemF]
    rw [Finset.card_eq_two.mpr ⟨(0 : ℕ), 1, (zero_ne_one : (0 : ℕ) ≠ 1), ?_⟩]
    · simp [hx0, bool_to_real]
    · ext a
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, -⟩
        rcases Finset.mem_union.mp ha with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · refine ⟨Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨0, n.pos⟩, Finset.mem_univ _, rfl⟩),
            fun b hb => le_of_eq (rtg_empty _ ?_ _ _ hb)⟩
          intro p q h
          obtain ⟨i, hi, _⟩ := h
          simp [hx0] at hi
        · refine ⟨Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨0, n.pos⟩, Finset.mem_univ _, rfl⟩),
            fun b hb => le_of_eq (rtg_empty _ ?_ _ _ hb)⟩
          intro p q h
          obtain ⟨i, hi, _⟩ := h
          simp [hx0] at hi
  have hOne : ∀ (c : Fin n → ℝ) (x : Bitstring n), (∃ i, getBit x i = true) →
      problemF n (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) : ProblemIndex n) x
        = -((1 + ∑ i, c i) + ∑ i, bool_to_real (getBit x i) * c i) := by
    rintro c x ⟨i, hi⟩
    simp only [problemF]
    rw [Finset.card_eq_one.mpr ⟨(0 : ℕ), ?_⟩]
    · simp
    · ext a
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hmin⟩
        rcases Finset.mem_union.mp ha with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
        · rfl
        · exact absurd (hmin 0 (Relation.ReflTransGen.single ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩))
            (by norm_num)
      · rintro rfl
        exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
          fun b _ => Nat.zero_le b⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ,
      c = fun (i : Fin n) => if i.val = 0 then (1 : ℝ) else 2 := ⟨_, rfl⟩
  have hW : (problemWitness n).val =
      (((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)), c) : ProblemIndex n) := by
    subst hc; rfl
  have hc0 : c ⟨0, n.pos⟩ = 1 := by simp [hc]
  have hc1 : c ⟨1, h1n⟩ = 2 := by simp [hc]
  have hcpos : ∀ l, 0 < c l := by
    intro l; by_cases h : l.val = 0 <;> simp [hc, h]
  have hWge : 2 ≤ ∑ l, c l := by
    have h1 : c ⟨1, h1n⟩ ≤ ∑ l, c l :=
      Finset.single_le_sum (f := c) (fun l _ => (hcpos l).le) (Finset.mem_univ _)
    linarith
  obtain ⟨y, hy1, hy2⟩ : ∃ y : Bitstring n, getBit y ⟨0, n.pos⟩ = true ∧
      ∀ l, l ≠ ⟨0, n.pos⟩ → getBit y l = false :=
    ⟨bitstring_ofFn (fun l => decide (l = ⟨0, n.pos⟩)), by simp [getBit_ofFn],
      fun l hl => by simp [getBit_ofFn, hl]⟩
  have hwy : ∑ l, bool_to_real (getBit y l) * c l = 1 := by
    rw [Finset.sum_eq_single (⟨0, n.pos⟩ : Fin n)]
    · rw [hy1, hc0]; simp [bool_to_real]
    · intro l _ hl; rw [hy2 l hl]; simp [bool_to_real]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw1 : ∑ l, bool_to_real (getBit (all_ones_bitstring n) l) * c l = ∑ l, c l := by
    simp [getBit_all_ones, bool_to_real]
  refine ⟨all_ones_bitstring n, ⟨y, ?_⟩, ⟨all_zeros_bitstring n, ?_⟩⟩
  · show problemF n (problemWitness n).val (all_ones_bitstring n)
      < problemF n (problemWitness n).val y
    rw [hW, hOne c (all_ones_bitstring n) ⟨⟨0, n.pos⟩, getBit_all_ones n _⟩,
      hOne c y ⟨⟨0, n.pos⟩, hy1⟩, hw1, hwy]
    linarith
  · show problemF n (problemWitness n).val (all_zeros_bitstring n)
      < problemF n (problemWitness n).val (all_ones_bitstring n)
    rw [hW, hZ c (all_zeros_bitstring n) (fun i => getBit_all_zeros n i),
      hOne c (all_ones_bitstring n) ⟨⟨0, n.pos⟩, getBit_all_ones n _⟩, hw1]
    linarith

-- @problem_facts
-- THIS RUN'S PROBLEM, AS IT WAS DESCRIBED IN ENGLISH:
--
--     A rural district wants to connect its villages to a fibre-optic network.
--
--     A survey has identified n possible cable routes. Each route runs between two different villages,
--     and each has a laying cost, which is a positive amount of money. Several routes may run between
--     the same pair of villages. The villages, the routes and the costs come from the survey, and they
--     differ from district to district. There are at least two villages, and the surveyed routes are
--     sufficient in the following sense: if all n routes were laid, a signal could travel from every
--     village to every other village, possibly passing through other villages on the way.
--
--     A plan says, for each of the n routes, whether it is laid or not. Under a plan, two villages
--     belong to the same group if a signal can travel from one to the other along laid routes, possibly
--     through other villages. A plan therefore splits the villages into one or more separate groups.
--
--     The district compares plans as follows. A plan that leaves fewer separate groups is always better
--     than a plan that leaves more. Of two plans that leave the same number of groups, the one whose
--     laid routes cost less in total is better.
--
--     The goal is to find a best plan: one that joins all villages into a single group and, among such
--     plans, has the smallest total cost.
--
--     The search for a plan is carried out without access to the survey. Which villages a route joins
--     and what it costs are not known. The only way to learn about them is to propose a plan and be
--     told a score that reflects the comparison above.
--
-- ITS FORMALISATION. Written by a language model from the description above and checked by Lean.
-- These five declarations are in the Lean preamble, so the names are always in scope:
--
--     def ProblemIndex (n : PNat) : Type := (Fin n → ℕ) × (Fin n → ℕ) × (Fin n → ℝ)
--
--     def problemInstanceSet (n : PNat) : Set (ProblemIndex n) :=
--       { z | (∀ i, z.1 i ≠ z.2.1 i) ∧ (∀ i, 0 < z.2.2 i) ∧
--           ∀ a ∈ Finset.image z.1 Finset.univ ∪ Finset.image z.2.1 Finset.univ,
--           ∀ b ∈ Finset.image z.1 Finset.univ ∪ Finset.image z.2.1 Finset.univ,
--             Relation.ReflTransGen (fun c d : ℕ => ∃ i, getBit (all_ones_bitstring n) i = true ∧
--               ((z.1 i = c ∧ z.2.1 i = d) ∨ (z.1 i = d ∧ z.2.1 i = c))) a b }
--
--     noncomputable def problemF (n : PNat) (z : ProblemIndex n) (x : Bitstring n) : ℝ :=
--       let adj : ℕ → ℕ → Prop := fun c d => ∃ i, getBit x i = true ∧
--         ((z.1 i = c ∧ z.2.1 i = d) ∨ (z.1 i = d ∧ z.2.1 i = c))
--       let E : Finset ℕ := Finset.image z.1 Finset.univ ∪ Finset.image z.2.1 Finset.univ
--       let k : ℕ := (E.filter (fun a => ∀ b, Relation.ReflTransGen adj a b → a ≤ b)).card
--       let w : ℝ := ∑ i, bool_to_real (getBit x i) * z.2.2 i
--       let W : ℝ := (∑ i, z.2.2 i);
--       (-((1 + W) * (k : ℝ) + w))
--
--     noncomputable abbrev problemClass (n : PNat) : FunctionClass (Bitstring n) where
--       indexType := ProblemIndex n
--       Instances := problemInstanceSet n
--       nonempty := ⟨(((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)),
--           (fun (i : Fin n) => if i.val = 0 then (1 : ℝ) else 2)) : ProblemIndex n), by
--         refine Set.mem_setOf.mpr ⟨fun _ => by simp, fun i => ?_, ?_⟩
--         · show (0 : ℝ) < (if i.val = 0 then (1 : ℝ) else 2)
--           split_ifs <;> norm_num
--         · intro a ha b hb
--           have key : ∀ c ∈ (Finset.image (fun _ : Fin n => (0 : ℕ)) Finset.univ ∪
--               Finset.image (fun _ : Fin n => (1 : ℕ)) Finset.univ), c = 0 ∨ c = 1 := by
--             intro c hc
--             rcases Finset.mem_union.mp hc with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
--             · left; rfl
--             · right; rfl
--           have i0 : Fin n := ⟨0, n.pos⟩
--           rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl
--           · exact Relation.ReflTransGen.refl
--           · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inl ⟨rfl, rfl⟩⟩
--           · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inr ⟨rfl, rfl⟩⟩
--           · exact Relation.ReflTransGen.refl⟩
--       F := fun z x => problemF n z.val x
--       measurable := fun _ _ _ => trivial
--
--     noncomputable def problemWitness (n : PNat) : (problemClass n).Instances :=
--       ⟨(((fun (_ : Fin n) => (0 : ℕ)), (fun (_ : Fin n) => (1 : ℕ)),
--           (fun (i : Fin n) => if i.val = 0 then (1 : ℝ) else 2)) : ProblemIndex n), by
--         refine Set.mem_setOf.mpr ⟨fun _ => by simp, fun i => ?_, ?_⟩
--         · show (0 : ℝ) < (if i.val = 0 then (1 : ℝ) else 2)
--           split_ifs <;> norm_num
--         · intro a ha b hb
--           have key : ∀ c ∈ (Finset.image (fun _ : Fin n => (0 : ℕ)) Finset.univ ∪
--               Finset.image (fun _ : Fin n => (1 : ℕ)) Finset.univ), c = 0 ∨ c = 1 := by
--             intro c hc
--             rcases Finset.mem_union.mp hc with h | h <;> obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
--             · left; rfl
--             · right; rfl
--           have i0 : Fin n := ⟨0, n.pos⟩
--           rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl
--           · exact Relation.ReflTransGen.refl
--           · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inl ⟨rfl, rfl⟩⟩
--           · exact Relation.ReflTransGen.single ⟨i0, getBit_all_ones n i0, Or.inr ⟨rfl, rfl⟩⟩
--           · exact Relation.ReflTransGen.refl⟩
--
-- `problemClass` is an `abbrev` assembled from the three definitions before it, so
-- `(problemClass n).F z x` is DEFINITIONALLY `problemF n z.val x`: `rfl`, `show` and
-- `simp [problemClass]` all see through it. `problemWitness n` is one concrete instance.
--
-- FACTS AVAILABLE ABOUT THIS OBJECTIVE. All five are proved in the preamble; use them by name.
--
--     theorem problem_F_nonconstant (n : PNat) (hn : 2 ≤ n) :
--         ∀ z : (problemClass n).Instances, ∃ x y : Bitstring n,
--           (problemClass n).F z x ≠ (problemClass n).F z y
--     theorem problem_no_constant_optimum (n : PNat) (hn : 2 ≤ n) :
--         ∀ x : Bitstring n, ∃ z : (problemClass n).Instances,
--           ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x)
--     theorem problem_instances_differ (n : PNat) (hn : 2 ≤ n) :
--         ∃ (z₁ z₂ : (problemClass n).Instances) (x : Bitstring n),
--           (problemClass n).F z₁ x ≠ (problemClass n).F z₂ x
--     theorem problem_optimum_exists (n : PNat) :
--         ∀ z : (problemClass n).Instances, ∃ x : Bitstring n,
--           ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x
--     theorem problem_witness_intermediate (n : PNat) (hn : 2 ≤ n) :
--         ∃ x : Bitstring n,
--           (∃ y : Bitstring n, (problemClass n).F (problemWitness n) x
--               < (problemClass n).F (problemWitness n) y) ∧
--           (∃ y : Bitstring n, (problemClass n).F (problemWitness n) y
--               < (problemClass n).F (problemWitness n) x)
--
--  · `problem_optimum_exists` gives a fitness-maximal point on every instance.
--  · `problem_witness_intermediate` is a search point of strictly intermediate fitness on
--    `problemWitness n`: the fact Stage 9d needs.
--  · The other three say that the class is not degenerate: the objective is not constant, no
--    single bitstring is optimal for every instance, and two instances differ somewhere.
-- NOTHING ELSE IS GIVEN ABOUT THIS OBJECTIVE: no range, no closed form for the optimum, no
-- statement about how it responds to a bit flip. A proof that needs such a fact has to state and
-- prove it from the five definitions above.
--
-- GENERIC BITSTRING FACTS, also in the preamble:
--
--     lemma onemax_le_sub_one_of_getBit_false {n : PNat} (x : Bitstring n) (v : Fin n)
--         (hv : getBit x v = false) : onemax x ≤ (n : ℝ) - 1
--     lemma onemax_eq_zero_iff {n : PNat} (x : Bitstring n) : onemax x = 0 ↔ x = all_zeros_bitstring n
--     lemma onemax_flipBit_split {n : PNat} (x : Bitstring n) (i : Fin n) :
--         onemax (flipBit x i) - onemax x = bool_to_real (!getBit x i) - bool_to_real (getBit x i)
--     lemma onemax_flipBit_of_false {n : PNat} (x : Bitstring n) (i : Fin n)
--         (h : getBit x i = false) : onemax (flipBit x i) = onemax x + 1
--     lemma onemax_flipBit_of_true {n : PNat} (x : Bitstring n) (i : Fin n)
--         (h : getBit x i = true) : onemax (flipBit x i) = onemax x - 1
