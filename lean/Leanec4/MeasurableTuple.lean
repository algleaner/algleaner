-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

--import Leanec4.OnePlusOne
import Leanec4.Common
--import Leanec4.RandomSearch

/-!
# Measurability toolkit for synthesized step functions

Hand-written, trusted library (NOT synthesized — lives below the pipeline's
expected-declaration filter). Provides:

1. A family of `Measurable.ite_*` lemmas, one per *syntactic guard shape*,
   so that `apply` unification is deterministic (no higher-order guessing).
2. `measurable_proj` — closes `Measurable (fun p => p.2.1.2.2.1)` at any
   depth/layout.
3. `measurable_tuple` — one-shot tactic that peels pairs, ifs, projections,
   arithmetic, sums, and pi-reindexing, leaving only "real" leaves
   (algorithm-specific samplers) unsolved.

Contract assumptions for synthesized step functions (Stage-1):
- state types are nested products of {Bitstring n, Bool, ℝ, ℕ, Fin k, rand source};
  variants are encoded as Bool tag × payload (NOT Sum/Option matches);
- branching uses `if _ then _ else _` with an *atomic* guard
  (Bool test, or a comparison of two ℝ-terms, or equality of two
  countable-type terms); conjunctions become nested ifs; no `dite`;
- destructuring `let`/`match` on *products* is fine (structure eta reduces
  them under `dsimp only`), but `match` on Bool/Sum/Option is not.
-/

set_option maxHeartbeats 400000

section MeasurableTupleLib

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-! ## Guard lemmas: Bool tests -/

lemma Measurable.ite_bool {b : α → Bool} {u v : α → β}
    {_ : ∀ a, Decidable (b a = true)}
    (hb : Measurable b) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => if b a = true then u a else v a) :=
  Measurable.ite (hb (measurableSet_singleton true)) hu hv

lemma Measurable.ite_bool_false {b : α → Bool} {u v : α → β}
    {_ : ∀ a, Decidable (b a = false)}
    (hb : Measurable b) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => if b a = false then u a else v a) :=
  Measurable.ite (hb (measurableSet_singleton false)) hu hv

/-! ## Guard lemmas: real comparisons -/

lemma Measurable.ite_le {f g : α → ℝ} {u v : α → β}
    {_ : ∀ a, Decidable (f a ≤ g a)}
    (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => if f a ≤ g a then u a else v a) :=
  Measurable.ite (measurableSet_le hf hg) hu hv

lemma Measurable.ite_ge {f g : α → ℝ} {u v : α → β}
    {_ : ∀ a, Decidable (f a ≥ g a)}
    (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => if f a ≥ g a then u a else v a) :=
  Measurable.ite (measurableSet_le hg hf) hu hv

lemma Measurable.ite_lt {f g : α → ℝ} {u v : α → β}
    {_ : ∀ a, Decidable (f a < g a)}
    (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => if f a < g a then u a else v a) :=
  Measurable.ite (measurableSet_lt hf hg) hu hv

lemma Measurable.ite_gt {f g : α → ℝ} {u v : α → β}
    {_ : ∀ a, Decidable (f a > g a)}
    (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => if f a > g a then u a else v a) :=
  Measurable.ite (measurableSet_lt hg hf) hu hv

lemma Measurable.ite_eq_real {f g : α → ℝ} {u v : α → β}
    {_ : ∀ a, Decidable (f a = g a)}
    (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => if f a = g a then u a else v a) :=
  Measurable.ite (measurableSet_eq_fun hf hg) hu hv

lemma Measurable.ite_ne_real {f g : α → ℝ} {u v : α → β}
    {_ : ∀ a, Decidable (f a ≠ g a)}
    (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => if f a ≠ g a then u a else v a) :=
  Measurable.ite (measurableSet_eq_fun hf hg).compl hu hv

/-! ## Guard lemmas: equality on countable discrete types
    (covers Bool, ℕ, Fin k, Bitstring n, …) -/

lemma Measurable.ite_eq_countable {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [Countable γ]
    {f g : α → γ} {u v : α → β}
    {_ : ∀ a, Decidable (f a = g a)}
    (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => if f a = g a then u a else v a) :=
  Measurable.ite (measurableSet_eq_fun_of_countable hf hg) hu hv

lemma Measurable.ite_ne_countable {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [Countable γ]
    {f g : α → γ} {u v : α → β}
    {_ : ∀ a, Decidable (f a ≠ g a)}
    (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => if f a ≠ g a then u a else v a) :=
  Measurable.ite (measurableSet_eq_fun_of_countable hf hg).compl hu hv

/-! ## Bool operations in components (`!`, `&&`, `||`, …) -/

lemma Measurable.bool_map {f : Bool → Bool} {b : α → Bool}
    (hb : Measurable b) :
    Measurable (fun a => f (b a)) :=
  (measurable_of_countable f).comp hb

lemma Measurable.bool_op {op : Bool → Bool → Bool} {b c : α → Bool}
    (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun a => op (b a) (c a)) :=
  (measurable_of_countable fun q : Bool × Bool => op q.1 q.2).comp (hb.prod_mk hc)

end MeasurableTupleLib

/-! ## Tactics -/

open Lean Elab Tactic Meta in
/-- `apply Measurable.prod_mk`, but only when the goal is `Measurable (fun a => (…, …))`
    with a *literal* pair body. Unguarded, `prod_mk` also matches any stuck
    product-valued term via structure eta, and `Measurable.fst/snd` then strip the
    projections back off — an infinite split/recombine loop. -/
elab "apply_prod_mk_literal" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Measurable 5 do
    throwError "goal is not a Measurable application"
  let f := ty.appArg!
  let isPair ← lambdaTelescope f fun _ body =>
    pure (body.getAppFn.isConstOf ``Prod.mk)
  unless isPair do throwError "function body is not a literal pair"
  let pm ← mkConstWithFreshMVarLevels ``Measurable.prod_mk
  liftMetaTactic fun m => m.apply pm

/-- Close `Measurable (fun p => p.2.1.2.2.1)` at any depth, any layout.
    Runs at reducible transparency: projection chains and eta-contraction
    need nothing more, and on any non-projection body it fails FAST instead
    of unfolding library definitions (which is what causes whnf storms when
    a leaf term is tried against the wrong goal). -/
macro "measurable_proj" : tactic =>
  `(tactic| (repeat' first
      | exact measurable_id
      | with_reducible apply Measurable.fst
      | with_reducible apply Measurable.snd))

/-- One-shot measurability for tuple-structured step functions: peels pairs,
    ifs (all guard shapes above), projections, real/ℕ/ENNReal arithmetic,
    Finset sums/products, ENNReal.toReal/ofReal, `Sum.elim`, and splits
    `Fin n → _` components index-wise. Leaves only "real" leaves unsolved:
    samplers            → exact (measurable_<sampler> …).comp (by measurable_proj)
                          or measurable_rand_bits_of_rand2_vec_joint n (by measurable_proj) (by measurable_proj)
    pi-reads at index   → exact (measurable_pi_apply _).comp (by measurable_proj)
    getBit reads        → exact (measurable_getBit _).comp (…the term feeding it…) -/
macro "measurable_tuple" : tactic =>
  `(tactic| (repeat' first
      | exact measurable_const
      | exact measurable_id
      | apply Measurable.ite_bool
      | apply Measurable.ite_bool_false
      | apply Measurable.ite_le
      | apply Measurable.ite_lt
      | apply Measurable.ite_ge
      | apply Measurable.ite_gt
      | apply Measurable.ite_eq_real
      | apply Measurable.ite_ne_real
      | apply Measurable.ite_eq_countable
      | apply Measurable.ite_ne_countable
      | apply Measurable.fst
      | apply Measurable.snd
      | apply_prod_mk_literal
      | (apply measurable_pi_lambda; intro _)
      | apply Measurable.add
      | apply Measurable.sub
      | apply Measurable.mul
      | apply Measurable.div
      | apply Measurable.neg
      | apply Measurable.max
      | apply Measurable.min
      | apply Measurable.ennreal_toReal
      | apply Measurable.ennreal_ofReal
      | (apply Finset.measurable_sum; intro _ _)
      | (apply Finset.measurable_prod; intro _ _)
      | apply Measurable.bool_op
      | apply Measurable.bool_map
      | apply Measurable.sumElim))

/-! ## Tests — one per feature -/

noncomputable section MeasurableTupleTests

-- Regression: the full algorithm0 step (destructuring lets, nested ifs,
-- Bool guard, ≥ guard, sampler leaf).

-- Real-comparison guard menu: ≤ < ≥ >
example : Measurable (fun p : ℝ × ℝ =>
    (if p.1 ≤ p.2 then p.1 else p.2,
     if p.1 < p.2 then p.2 else p.1,
     if p.1 ≥ p.2 then p.1 else p.2,
     if p.1 > p.2 then p.2 else p.1)) := by
  measurable_tuple

-- Real equality / disequality guards
example : Measurable (fun p : ℝ × ℝ =>
    (if p.1 = p.2 then p.1 else p.2,
     if p.1 ≠ p.2 then p.1 else p.2)) := by
  measurable_tuple

-- Countable equality guard: Bitstring comparison
example (n : PNat) : Measurable (fun p : Bitstring n × Bitstring n × ℝ =>
    if p.1 = p.2.1 then p.2.2 else 0) := by
  measurable_tuple

-- Countable equality guard: ℕ counter comparison to a constant
example : Measurable (fun p : ℕ × ℝ => if p.1 = 100 then p.2 else 0) := by
  measurable_tuple

-- Bool guards, both polarities
example : Measurable (fun p : Bool × ℝ =>
    (if p.1 = true then p.2 else 1, if p.1 = false then p.2 else 1)) := by
  measurable_tuple

-- Arithmetic in components
example : Measurable (fun p : ℝ × ℝ × ℝ =>
    (p.1 * p.2.1 - p.2.2 / 2 + max p.1 p.2.2, min (-p.1) (p.2.1 + 3))) := by
  measurable_tuple

-- Sum-typed state, Sum.elim form (top level)
example (n : PNat) : Measurable
    (Sum.elim (fun x : Bitstring n => (x, (0:ℝ)))
              (fun q : Bitstring n × ℝ => q)) := by
  measurable_tuple

-- Sum-typed state written as a match (the shape a model might emit).
-- A stuck matcher does not unify with `Sum.elim`, so the recipe is a
-- one-line `have`-bridge (`cases s <;> rfl`) before `measurable_tuple`.
example (n : PNat) : Measurable
    (fun s : Sum (Bitstring n) (Bitstring n × ℝ) =>
      match s with
      | Sum.inl x => (x, (0:ℝ))
      | Sum.inr q => q) := by
  have h : (fun s : Sum (Bitstring n) (Bitstring n × ℝ) =>
      match s with
      | Sum.inl x => (x, (0:ℝ))
      | Sum.inr q => q)
      = Sum.elim (fun x => (x, (0:ℝ))) (fun q => q) := by
    funext s; cases s <;> rfl
  rw [h]
  measurable_tuple

-- Pi-reindexing of the random source: the macro splits the pi component
-- index-wise; the reindexed read is the remaining leaf.
example : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × ℝ =>
    ((fun i => p.1 (i + 1)), p.2)) := by
  measurable_tuple
  all_goals exact (measurable_pi_apply _).comp (by measurable_proj)

-- Learned-bias update component (algorithm1-style): the pi-split decomposes
-- the clamp automatically (ofReal/max/min/mul/add/toReal/ite_bool); the
-- remaining leaves are the getBit∘sampler guard and bias reads at index i.
example (n : PNat) : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × (Fin n → ENNReal) × ℝ =>
    fun i => ENNReal.ofReal (max 0.05 (min 0.95
      (0.7 * (p.2.1 i).toReal +
       0.3 * (if getBit (rand_bits_of_rand2_vec n (fun j => p.2.1 j) p.1) i = true
              then 0.85 else 0.15))))) := by
  measurable_tuple
  any_goals (refine ((measurable_getBit _).comp
    (measurable_rand_bits_of_rand2_vec_joint n ?_ ?_)) <;> measurable_proj)
  all_goals (refine (measurable_pi_apply _).comp ?_; measurable_proj)

-- Bool operations in components
example : Measurable (fun p : Bool × Bool × ℝ =>
    (!p.1, p.1 && p.2.1, p.1 || !p.2.1, p.2.2)) := by
  measurable_tuple

/-! ### Potential-function shapes (Stage 9: `Potential.measurable`) -/

-- Coarse 0/1 potential (potential0 style): countable-equality guard, constant branches
example (n : PNat) (z : Bitstring n) :
    Measurable (fun s : Bitstring n × Bool × Bitstring n × ℝ =>
      if s.1 = z then (0:ℝ) else 1) := by
  measurable_tuple

-- Fine-grained fitness-reading potential: 1 - bestFitness/n
example (n : PNat) : Measurable (fun s : Bitstring n × Bool × Bitstring n × ℝ =>
    1 - s.2.2.2 / (n:ℝ)) := by
  measurable_tuple

-- Learned-bias potential: 1 - (∑ i, (bias i).toReal)/n.
-- measurable_tuple peels sub/div/sum/toReal; the bias-vector read at index i
-- is the one remaining leaf, closed by the pi-apply composition.
example (n : PNat) : Measurable (fun s : Bitstring n × (Fin n → ENNReal) × ℝ =>
    1 - (∑ i : Fin n, (s.2.1 i).toReal) / (n:ℝ)) := by
  measurable_tuple
  all_goals exact (measurable_pi_apply _).comp (by measurable_proj)

-- Bit-reading guard (getBit leaf)
example (n : PNat) (i : Fin n) : Measurable (fun s : Bitstring n × ℝ =>
    if getBit s.1 i = true then s.2 else 0) := by
  measurable_tuple
  all_goals exact (measurable_getBit i).comp (by measurable_proj)

end MeasurableTupleTests
