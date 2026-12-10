REVISED IMPLEMENTATION of the Stage-0 design (same state layout `(nextQuery, t, adj)`, same query,
same sampler and bias vector, same probe/record/solve mechanism and the same drift story). ONE
structural correction, forced by the Stage-5 failure of the literal lock: the plan now INTERLEAVES a
solve query after every probe — probe pair `t/2` at EVEN t, query `solvePoint adj` at ODD t, schedule
length `2·n·(k+1)` (pairs at distance ≤ k+1 so the schedule is non-empty even for k = 0) — so the bit
recorded at step t is read by the query at step t+1 (O4 observable in two steps, as Stage 5 demands).
`solvePoint` is now `Classical.choose` of the named spec `Alg1State.solveSpec` (a term, no tactics),
so later stages can use `Classical.choose_spec (Alg1State.solveSpec n adj)` directly.
state_layout: (nextQuery : Bitstring n, t : ℕ, adj : Fin n → Fin n → Bool); query = state.1.

```lean4
abbrev Alg1State (n : PNat) : Type := Bitstring n × ℕ × (Fin n → Fin n → Bool)
where
  probeA (t : ℕ) : ℕ := t / (bandwidthBound + 1)
  probeB (t : ℕ) : ℕ := t / (bandwidthBound + 1) + 1 + t % (bandwidthBound + 1)
  probePoint (n : PNat) (t : ℕ) : Bitstring n :=
    bitstring_ofFn (fun i : Fin n =>
      if (i:ℕ) = probeA t then false else if (i:ℕ) = probeB t then false else true)
  popcount (n : PNat) (x : Bitstring n) : ℕ :=
    (Finset.univ.filter (fun i : Fin n => getBit x i = true)).card
  solveSpec (n : PNat) (adj : Fin n → Fin n → Bool) :
      ∃ x : Bitstring n,
        (∀ u v : Fin n, adj u v = true → getBit x u = true ∨ getBit x v = true) ∧
        ∀ y : Bitstring n,
          (∀ u v : Fin n, adj u v = true → getBit y u = true ∨ getBit y v = true) →
            (Finset.univ.filter (fun i : Fin n => getBit x i = true)).card ≤
              (Finset.univ.filter (fun i : Fin n => getBit y i = true)).card :=
    let hne : ∃ m : ℕ, ∃ x : Bitstring n,
        (∀ u v : Fin n, adj u v = true → getBit x u = true ∨ getBit x v = true) ∧
          (Finset.univ.filter (fun i : Fin n => getBit x i = true)).card = m :=
      ⟨(Finset.univ.filter (fun i : Fin n => getBit (all_ones_bitstring n) i = true)).card,
        all_ones_bitstring n, fun u v _ => Or.inl (getBit_all_ones n u), rfl⟩
    ⟨Classical.choose (Nat.find_spec hne), (Classical.choose_spec (Nat.find_spec hne)).1,
      fun y hy => le_of_eq_of_le (Classical.choose_spec (Nat.find_spec hne)).2
        (Nat.find_min' hne ⟨y, hy, rfl⟩)⟩
  solvePoint (n : PNat) (adj : Fin n → Fin n → Bool) : Bitstring n :=
    Classical.choose (solveSpec n adj)
  plan (n : PNat) (t : ℕ) (adj : Fin n → Fin n → Bool) : Bitstring n :=
    if t % 2 = 0 then
      (if t < 2 * ((n:ℕ) * (bandwidthBound + 1)) then probePoint n (t / 2) else solvePoint n adj)
    else solvePoint n adj
  biasVec (n : PNat) (y : Bitstring n) : Fin n → ENNReal :=
    fun i => if getBit y i then ((n:ℕ):ENNReal) / (((n:ℕ):ENNReal) + 1)
             else (1:ENNReal) / (((n:ℕ):ENNReal) + 1)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

noncomputable def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  let adj0 : Fin n → Fin n → Bool := fun _ _ => false
  (rand_bits_of_rand2_vec n (Alg1State.biasVec n (Alg1State.plan n 0 adj0)) rand, 0, adj0)

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, f) := p
  let (q, t, adj) := state
  let isEdge : Bool := if f < -((n:ℕ):ℝ) then true else false
  let hit : Bool := if q = Alg1State.plan n t adj then true else false
  let t' : ℕ := if hit then (if t < 2 * ((n:ℕ) * (bandwidthBound + 1)) then t + 1 else t) else t
  let adj' : Fin n → Fin n → Bool :=
    if hit then
      (if t < 2 * ((n:ℕ) * (bandwidthBound + 1)) then
        (if t % 2 = 0 then
          (fun u v => if (u:ℕ) = Alg1State.probeA (t / 2) then
              (if (v:ℕ) = Alg1State.probeB (t / 2) then isEdge else adj u v) else adj u v)
        else adj)
      else adj)
    else adj
  (rand_bits_of_rand2_vec n (Alg1State.biasVec n (Alg1State.plan n t' adj')) rand, t', adj')
```
