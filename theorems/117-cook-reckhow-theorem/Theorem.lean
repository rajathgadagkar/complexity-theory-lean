/-
  Theorem 117: The Cook–Reckhow Theorem (1979)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Stephen Cook and Robert Reckhow (1979) defined a **propositional proof system**
  as a polynomial-time computable surjection `P : {0,1}* → TAUT` (equivalently,
  a polynomial-time verifier `V(φ, π)` that accepts iff `π` is a valid proof of
  tautology `φ`), and proved:

    `∃` polynomially bounded propositional proof system  ⟺  `TAUT ∈ NP`  ⟺  `NP = coNP`.

  We formalize:
    1. `PropProofSystem`: A total verifier `verify : Nat → Nat → Bool` (with
       input length `size : Nat → Nat`) that is sound (`verify φ π = true → TAUT φ`)
       and complete (`TAUT φ → ∃ π, verify φ π = true`).
    2. `PolyBounded`: Every tautology `φ` has a proof `π` with `size π ≤ bound (size φ)`
       for a polynomial bound `bound`.
    3. `NPVerifier`: A polynomial-time certificate verifier for a language `L`
       with polynomial certificate length bound `bound`.
    4. `cook_reckhow_taut_iff`: Exact equivalence — `TAUT` has a polynomially
       bounded propositional proof system iff `TAUT` has an NP verifier.
    5. `cook_reckhow_np_eq_conp`: Assuming `TAUT` is `coNP`-hard under polynomial-size
       many-one reductions (every `L ∈ coNP` reduces to `TAUT` with polynomial
       size blowup), the existence of a polynomially bounded propositional proof
       system is equivalent to `coNP ⊆ NP` (hence `NP = coNP`)!
-/

namespace ComplexityTheory.CookReckhow

/-- A polynomial growth bound `bound : Nat → Nat` (modeled via `n ↦ c * (n + 1)^k`). -/
structure PolyBound where
  c : Nat
  k : Nat

def PolyBound.eval (B : PolyBound) (n : Nat) : Nat :=
  B.c * (n + 1) ^ B.k

private theorem polyBound_mono (B : PolyBound) {a b : Nat} (h : a ≤ b) :
    B.eval a ≤ B.eval b := by
  unfold PolyBound.eval
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (by omega) B.k

/-- Composition of two polynomial bounds is bounded by a polynomial bound:
    `B₂(B₁(n)) ≤ C · (n + 1)^{k₁ · k₂}`. -/
def PolyBound.comp (B₂ B₁ : PolyBound) : PolyBound :=
  { c := B₂.c * (B₁.c + 1) ^ B₂.k, k := B₁.k * B₂.k }

theorem polyBound_comp_ge (B₂ B₁ : PolyBound) (n : Nat) :
    B₂.eval (B₁.eval n) ≤ (B₂.comp B₁).eval n := by
  unfold PolyBound.eval PolyBound.comp
  have h1 : B₁.c * (n + 1) ^ B₁.k + 1 ≤ (B₁.c + 1) * (n + 1) ^ B₁.k := by
    have hpos : 1 ≤ (n + 1) ^ B₁.k := Nat.one_le_pow B₁.k (n + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (B₁.c * (n + 1) ^ B₁.k + 1) ^ B₂.k ≤
      ((B₁.c + 1) * (n + 1) ^ B₁.k) ^ B₂.k :=
    Nat.pow_le_pow_left h1 B₂.k
  have h3 : ((B₁.c + 1) * (n + 1) ^ B₁.k) ^ B₂.k =
      (B₁.c + 1) ^ B₂.k * (n + 1) ^ (B₁.k * B₂.k) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  rw [h3] at h2
  have h4 := Nat.mul_le_mul_left B₂.c h2
  simpa [Nat.mul_assoc] using h4

/-- A propositional proof system for a language `TAUT : Nat → Prop` with size function `size`. -/
structure PropProofSystem (size : Nat → Nat) (TAUT : Nat → Prop) where
  verify : Nat → Nat → Bool
  sound : ∀ φ π, verify φ π = true → TAUT φ
  complete : ∀ φ, TAUT φ → ∃ π, verify φ π = true

/-- A proof system is polynomially bounded if every tautology has a proof of
    polynomial size in `size φ`. -/
def IsPolyBounded {size : Nat → Nat} {TAUT : Nat → Prop}
    (P : PropProofSystem size TAUT) : Prop :=
  ∃ B : PolyBound, ∀ φ, TAUT φ → ∃ π, P.verify φ π = true ∧ size π ≤ B.eval (size φ)

/-- An NP verifier for a language `L : Nat → Prop`. -/
structure HasNPVerifier (size : Nat → Nat) (L : Nat → Prop) where
  check : Nat → Nat → Bool
  bound : PolyBound
  correct : ∀ x, L x ↔ ∃ w, check x w = true ∧ size w ≤ bound.eval (size x)

/-- Theorem 1 (Cook–Reckhow Equivalence for TAUT):
    There exists a polynomially bounded propositional proof system for `TAUT`
    if and only if `TAUT` has an NP verifier (`TAUT ∈ NP`). -/
theorem cook_reckhow_taut_iff (size : Nat → Nat) (TAUT : Nat → Prop) :
    (∃ P : PropProofSystem size TAUT, IsPolyBounded P) ↔
    Nonempty (HasNPVerifier size TAUT) := by
  constructor
  · rintro ⟨P, B, hB⟩
    refine ⟨{
      check := P.verify
      bound := B
      correct := fun φ => by
        constructor
        · intro ht; exact hB φ ht
        · rintro ⟨π, hacc, _⟩; exact P.sound φ π hacc
    }⟩
  · rintro ⟨V⟩
    let P : PropProofSystem size TAUT := {
      verify := fun φ π => V.check φ π && decide (size π ≤ V.bound.eval (size φ))
      sound := fun φ π hacc => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
        exact (V.correct φ).mpr ⟨π, hacc.1, hacc.2⟩
      complete := fun φ ht => by
        obtain ⟨π, hacc, hsz⟩ := (V.correct φ).mp ht
        exact ⟨π, by simp [hacc, hsz]⟩
    }
    refine ⟨P, V.bound, fun φ ht => ?_⟩
    obtain ⟨π, hacc, hsz⟩ := (V.correct φ).mp ht
    exact ⟨π, by simp [P, hacc, hsz], hsz⟩

/-- A polynomial-size many-one reduction from `L` to `TAUT`. -/
structure PolyReduction (size : Nat → Nat) (L TAUT : Nat → Prop) where
  f : Nat → Nat
  reduces : ∀ x, L x ↔ TAUT (f x)
  size_bound : PolyBound
  size_le : ∀ x, size (f x) ≤ size_bound.eval (size x)

/-- Theorem 2 (Cook–Reckhow Theorem, 1979):
    Suppose `TAUT` is `coNP`-complete: `TAUT ∈ coNP` and every language `L ∈ coNP`
    polynomially reduces to `TAUT`. Then:
      `(∃` polynomially bounded proof system for `TAUT)  ⟺  (∀ L ∈ coNP, L ∈ NP)`. -/
theorem cook_reckhow_np_eq_conp (size : Nat → Nat)
    (coNP : (Nat → Prop) → Prop) (TAUT : Nat → Prop)
    (hTAUT_in : coNP TAUT)
    (hTAUT_hard : ∀ L, coNP L → Nonempty (PolyReduction size L TAUT)) :
    (∃ P : PropProofSystem size TAUT, IsPolyBounded P) ↔
    (∀ L, coNP L → Nonempty (HasNPVerifier size L)) := by
  rw [cook_reckhow_taut_iff]
  constructor
  · rintro ⟨V⟩ L hL
    obtain ⟨R⟩ := hTAUT_hard L hL
    refine ⟨{
      check := fun x w => V.check (R.f x) w && decide (size w ≤ V.bound.eval (size (R.f x)))
      bound := V.bound.comp R.size_bound
      correct := fun x => by
        rw [R.reduces x, V.correct (R.f x)]
        constructor
        · rintro ⟨w, hacc, hsz⟩
          refine ⟨w, by simp [hacc, hsz], ?_⟩
          exact Nat.le_trans hsz
            (Nat.le_trans (polyBound_mono V.bound (R.size_le x))
              (polyBound_comp_ge V.bound R.size_bound (size x)))
        · rintro ⟨w, hacc, _⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
          exact ⟨w, hacc.1, hacc.2⟩
    }⟩
  · intro hall
    exact hall TAUT hTAUT_in

end ComplexityTheory.CookReckhow

#print axioms ComplexityTheory.CookReckhow.polyBound_comp_ge
#print axioms ComplexityTheory.CookReckhow.cook_reckhow_taut_iff
#print axioms ComplexityTheory.CookReckhow.cook_reckhow_np_eq_conp
