Diagnosis: the stage extracts ONLY the four named declarations, so my separate helper `def`s
(probeA/probeB/probePoint/solvePoint/plan/biasVec) were dropped and every reference became an
unknown identifier. Fix: the helpers now live in a `where` block attached to `Alg1State` itself (so
they are part of the first extracted declaration, named `Alg1State.plan` etc.), and init/step
reference them by those names. Term mode throughout (the one proof object is an anonymous-constructor
term, no tactics). Logic is unchanged from the design lock.

```lean4
abbrev Alg1State (n : PNat) : Type := Bitstring n × ℕ × (Fin n → Fin n → Bool)
where
  probeA (t : ℕ) : ℕ := t / bandwidthBound
  probeB (t : ℕ) : ℕ := t / bandwidthBound + 1 + t % bandwidthBound
  probePoint (n : PNat) (t : ℕ) : Bitstring n :=
    bitstring_ofFn (fun i : Fin n =>
      if (i:ℕ) = probeA t then false else if (i:ℕ) = probeB t then false else true)
  popcount (n : PNat) (x : Bitstring n) : ℕ :=
    (Finset.univ.filter (fun i : Fin n => getBit x i = true)).card
  solvePoint (n : PNat) (adj : Fin n → Fin n → Bool) : Bitstring n :=
    Classical.choose (Nat.find_spec
      (⟨(Finset.univ.filter (fun i : Fin n => getBit (all_ones_bitstring n) i = true)).card,
          all_ones_bitstring n, fun u v _ => Or.inl (getBit_all_ones n u), rfl⟩ :
        ∃ m : ℕ, ∃ x : Bitstring n,
          (∀ u v : Fin n, adj u v = true → getBit x u = true ∨ getBit x v = true) ∧
            (Finset.univ.filter (fun i : Fin n => getBit x i = true)).card = m))
  plan (n : PNat) (t : ℕ) (adj : Fin n → Fin n → Bool) : Bitstring n :=
    if t < (n:ℕ) * bandwidthBound then probePoint n t else solvePoint n adj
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
  let t' : ℕ := if hit then (if t < (n:ℕ) * bandwidthBound then t + 1 else t) else t
  let adj' : Fin n → Fin n → Bool :=
    if hit then
      (if t < (n:ℕ) * bandwidthBound then
        (fun u v => if (u:ℕ) = Alg1State.probeA t then
            (if (v:ℕ) = Alg1State.probeB t then isEdge else adj u v) else adj u v)
      else adj)
    else adj
  (rand_bits_of_rand2_vec n (Alg1State.biasVec n (Alg1State.plan n t' adj')) rand, t', adj')
```
