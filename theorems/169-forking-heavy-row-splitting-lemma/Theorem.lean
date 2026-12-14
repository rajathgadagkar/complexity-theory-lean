/-!
# Theorem 169: Pointcheval–Stern Heavy-Row Splitting & Forking Lemma Core

In 1996/2000, David Pointcheval and Jacques Stern proved the **Splitting Lemma** and
**Forking Lemma**, the core probabilistic engine that extracts witnesses from rewound
interactive proofs and Fiat–Shamir signatures.

Given a Boolean acceptance matrix `A : Fin R → Fin C → Bool` (rows = first-round
randomness `r ∈ Fin R`, columns = challenges `c ∈ Fin C`) with total accepting mass
`S = ∑_{r, c} [A r c = true]`:
1. `heavy_mass_lower_bound` (Pointcheval–Stern Splitting Lemma): For any threshold `t`,
   the accepting entries lying in heavy rows (`rowSum r ≥ t`) total at least `S - R * t`,
   and when `S ≥ R * t + 1` a heavy row with `rowSum r ≥ t + 1` necessarily exists
   (`heavy_row_exists`).
2. `forking_cauchy_schwarz`: The number of **forking pairs** `(r, c₁, c₂)` with
   `c₁ ≠ c₂` and `A r c₁ = true ∧ A r c₂ = true` satisfies the exact Cauchy–Schwarz
   lower bound:
   `S * S ≤ R * (forkPairs A + S)`,
   i.e., `R * forkPairs A ≥ S * (S - R)`.
-/

namespace ComplexityTheory.ForkingSplittingLemma

/-- Sum of `f : Fin k → Nat`. -/
def finSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f =>
    f ⟨0, Nat.zero_lt_succ k⟩ +
    finSum (fun i : Fin k => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

theorem finSum_congr {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [h]; congr 1; exact ih _ _ (fun i => h _)

theorem finSum_add {k : Nat} (f g : Fin k → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih]; omega

theorem finSum_le {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h0 := h ⟨0, Nat.zero_lt_succ k⟩
    have hr := ih _ _ (fun i => h ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
    omega

theorem finSum_const (k c : Nat) : finSum (fun _ : Fin k => c) = k * c := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Nat.succ_mul]; omega

theorem finSum_mul_left {k : Nat} (c : Nat) (f : Fin k → Nat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Nat.mul_add]

theorem finSum_mul_right {k : Nat} (f : Fin k → Nat) (c : Nat) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Nat.add_mul]

/-- Row acceptance count `rowSum A r = |{c : A r c = true}|`. -/
def rowSum {R C : Nat} (A : Fin R → Fin C → Bool) (r : Fin R) : Nat :=
  finSum (fun c : Fin C => if A r c then 1 else 0)

/-- Total acceptance count `totalMass A = ∑_r rowSum A r`. -/
def totalMass {R C : Nat} (A : Fin R → Fin C → Bool) : Nat :=
  finSum (fun r : Fin R => rowSum A r)

/-- Accepting mass concentrated in heavy rows (`rowSum A r ≥ t`). -/
def heavyMass {R C : Nat} (A : Fin R → Fin C → Bool) (t : Nat) : Nat :=
  finSum (fun r : Fin R => if t ≤ rowSum A r then rowSum A r else 0)

/-- **Pointcheval–Stern Heavy-Row Splitting Lemma (1996/2000)**:
    The accepting entries inside heavy rows (`rowSum A r ≥ t`) satisfy
    `totalMass A ≤ heavyMass A t + R * t` (equivalently `heavyMass A t ≥ totalMass A - R * t`). -/
theorem heavy_mass_lower_bound {R C : Nat} (A : Fin R → Fin C → Bool) (t : Nat) :
    totalMass A ≤ heavyMass A t + R * t := by
  have hsplit : totalMass A =
      heavyMass A t + finSum (fun r : Fin R => if t ≤ rowSum A r then 0 else rowSum A r) := by
    simp only [totalMass, heavyMass, ← finSum_add]
    apply finSum_congr; intro r
    by_cases h : t ≤ rowSum A r <;> simp [h]
  have hlight : finSum (fun r : Fin R => if t ≤ rowSum A r then 0 else rowSum A r) ≤ R * t := by
    have hle := finSum_le (fun r : Fin R => if t ≤ rowSum A r then 0 else rowSum A r)
                          (fun _ : Fin R => t) (fun r => by by_cases h : t ≤ rowSum A r <;> simp [h]; omega)
    rw [finSum_const] at hle
    exact hle
  omega

/-- **Heavy-Row Existence Corollary**:
    If `totalMass A > R * t`, then there exists a heavy row `r` with `rowSum A r ≥ t + 1`. -/
theorem heavy_row_exists {R C : Nat} (A : Fin R → Fin C → Bool) (t : Nat)
    (hMass : R * t < totalMass A) :
    ∃ r : Fin R, t + 1 ≤ rowSum A r := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ r : Fin R, rowSum A r ≤ t := by
    intro r
    apply Classical.byContradiction
    intro hgt
    exact hno ⟨r, by omega⟩
  have hle : totalMass A ≤ R * t := by
    have h1 := finSum_le (fun r : Fin R => rowSum A r) (fun _ : Fin R => t) hall
    rw [finSum_const] at h1
    exact h1
  omega

/-! ### Part 2: Cauchy–Schwarz Forking Pairs Lower Bound -/

/-- Exact finite Cauchy–Schwarz inequality on `Nat`:
    `(∑_{i < R} f i)² ≤ R * ∑_{i < R} (f i)²`. -/
theorem cauchy_schwarz_nat : ∀ {R : Nat} (f : Fin R → Nat),
    finSum f * finSum f ≤ R * finSum (fun i => f i * f i)
  | 0, _ => by simp [finSum]
  | R + 1, f => by
    let a := f ⟨0, Nat.zero_lt_succ R⟩
    let f' : Fin R → Nat := fun i => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
    simp only [finSum]
    change (a + finSum f') * (a + finSum f') ≤ (R + 1) * (a * a + finSum (fun i => f' i * f' i))
    have ih := cauchy_schwarz_nat f'
    -- Cross-term bound: `2 * a * finSum f' ≤ R * a² + finSum (f'²)`
    -- Because for each `i`, `2 * a * f' i ≤ a² + (f' i)²`.
    have hcross : 2 * a * finSum f' ≤ R * (a * a) + finSum (fun i => f' i * f' i) := by
      rw [← finSum_mul_left, ← finSum_const R (a * a), ← finSum_add]
      apply finSum_le; intro i
      by_cases hle : a ≤ f' i
      · have h1 : a * (f' i - a) + a * a = a * f' i := by rw [← Nat.mul_add]; congr 1; omega
        have h2 : f' i * (f' i - a) + f' i * a = f' i * f' i := by rw [← Nat.mul_add]; congr 1; omega
        have h3 : a * (f' i - a) ≤ f' i * (f' i - a) := Nat.mul_le_mul_right _ hle
        have hcomm : f' i * a = a * f' i := Nat.mul_comm _ _
        have hassoc : 2 * a * f' i = 2 * (a * f' i) := Nat.mul_assoc 2 a (f' i)
        omega
      · have hle' : f' i ≤ a := by omega
        have h1 : f' i * (a - f' i) + f' i * f' i = f' i * a := by rw [← Nat.mul_add]; congr 1; omega
        have h2 : a * (a - f' i) + a * f' i = a * a := by rw [← Nat.mul_add]; congr 1; omega
        have h3 : f' i * (a - f' i) ≤ a * (a - f' i) := Nat.mul_le_mul_right _ hle'
        have hcomm : f' i * a = a * f' i := Nat.mul_comm _ _
        have hassoc : 2 * a * f' i = 2 * (a * f' i) := Nat.mul_assoc 2 a (f' i)
        omega
    have hLHS : (a + finSum f') * (a + finSum f') =
        a * a + 2 * a * finSum f' + finSum f' * finSum f' := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (finSum f') a, Nat.mul_assoc 2 a]; omega
    have hRHS : (R + 1) * (a * a + finSum (fun i => f' i * f' i)) =
        a * a + R * (a * a) + finSum (fun i => f' i * f' i) + R * finSum (fun i => f' i * f' i) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
    rw [hLHS, hRHS]
    omega

/-- Number of ordered **forking pairs** `(r, c₁, c₂)` with `c₁ ≠ c₂` and
    `A r c₁ = true ∧ A r c₂ = true`. -/
def forkPairs {R C : Nat} (A : Fin R → Fin C → Bool) : Nat :=
  finSum (fun r : Fin R =>
    finSum (fun c₁ : Fin C =>
      finSum (fun c₂ : Fin C => if c₁ ≠ c₂ ∧ A r c₁ = true ∧ A r c₂ = true then 1 else 0)))

/-- Exact per-row identity: `rowForks r + rowSum r = (rowSum r)²`. -/
theorem row_forks_add_sum {R C : Nat} (A : Fin R → Fin C → Bool) (r : Fin R) :
    finSum (fun c₁ : Fin C =>
      finSum (fun c₂ : Fin C => if c₁ ≠ c₂ ∧ A r c₁ = true ∧ A r c₂ = true then 1 else 0)) +
    rowSum A r = rowSum A r * rowSum A r := by
  have hsq : rowSum A r * rowSum A r =
      finSum (fun c₁ : Fin C =>
        finSum (fun c₂ : Fin C => if A r c₁ = true ∧ A r c₂ = true then 1 else 0)) := by
    simp only [rowSum]
    rw [← finSum_mul_right]
    apply finSum_congr; intro c₁
    rw [← finSum_mul_left]
    apply finSum_congr; intro c₂
    cases A r c₁ <;> cases A r c₂ <;> decide
  have hdiag : rowSum A r =
      finSum (fun c₁ : Fin C =>
        finSum (fun c₂ : Fin C => if c₁ = c₂ ∧ A r c₁ = true ∧ A r c₂ = true then 1 else 0)) := by
    simp only [rowSum]
    apply finSum_congr; intro c₁
    have hsingle : ∀ {m : Nat} (idx : Fin m) (v : Nat),
        finSum (fun j : Fin m => if idx = j then v else 0) = v := by
      intro m
      induction m with
      | zero => intro idx; exact Fin.elim0 idx
      | succ m ih =>
        intro idx v
        cases idx with
        | mk iv hiv =>
          cases iv with
          | zero =>
            simp only [finSum, ↓reduceIte]
            have hz : finSum (fun j : Fin m =>
                if (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩
                then v else 0) = 0 := by
              rw [finSum_congr _ (fun _ => 0) (fun j => by
                simp)]
              rw [finSum_const]; simp
            omega
          | succ iv' =>
            simp only [finSum]
            have hne0 : (⟨iv' + 1, hiv⟩ : Fin (m + 1)) ≠ ⟨0, Nat.zero_lt_succ m⟩ := by
              intro e; have := congrArg Fin.val e; simp at this
            simp only [hne0, ↓reduceIte, Nat.zero_add]
            rw [finSum_congr _ (fun j : Fin m => if ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ = j then v else 0)
              (fun j => by
                by_cases hj : ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ = j
                · subst hj; simp
                · have hne : (⟨iv' + 1, hiv⟩ : Fin (m + 1)) ≠ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ := by
                    intro e; apply hj; exact Fin.ext (by have := congrArg Fin.val e; simp at this; omega)
                  simp [hj, hne])]
            exact ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ v
    rw [← hsingle c₁ (if A r c₁ = true then 1 else 0)]
    apply finSum_congr; intro c₂
    by_cases heq : c₁ = c₂
    · subst heq; cases A r c₁ <;> simp
    · simp [heq]
  rw [hsq, hdiag, ← finSum_add]
  apply finSum_congr; intro c₁
  rw [← finSum_add]
  apply finSum_congr; intro c₂
  by_cases heq : c₁ = c₂ <;> cases A r c₁ <;> cases A r c₂ <;> simp [heq]

/-- **Forking Lemma Core (Cauchy–Schwarz Collision Lower Bound)**:
    For any Boolean acceptance matrix `A : Fin R → Fin C → Bool` with total accepting
    entries `S = totalMass A`, the number of forking pairs `(r, c₁, c₂)` (`c₁ ≠ c₂`,
    both accepting) satisfies `S² ≤ R · (forkPairs A + S)`. -/
theorem forking_cauchy_schwarz {R C : Nat} (A : Fin R → Fin C → Bool) :
    totalMass A * totalMass A ≤ R * (forkPairs A + totalMass A) := by
  have hcs := cauchy_schwarz_nat (fun r : Fin R => rowSum A r)
  have hsum : forkPairs A + totalMass A = finSum (fun r : Fin R => rowSum A r * rowSum A r) := by
    simp only [forkPairs, totalMass, ← finSum_add]
    apply finSum_congr; intro r
    exact row_forks_add_sum A r
  rw [hsum]
  exact hcs

#print axioms heavy_mass_lower_bound
#print axioms heavy_row_exists
#print axioms cauchy_schwarz_nat
#print axioms forking_cauchy_schwarz

end ComplexityTheory.ForkingSplittingLemma
