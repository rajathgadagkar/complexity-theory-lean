/-!
# Theorem 160: Minsky–Papert Perceptrons Theorem (`XOR` & `PARITY` Degree Lower Bound)

In their 1969 monograph *Perceptrons*, Marvin Minsky and Seymour Papert proved fundamental
limitations of linear and polynomial threshold functions (PTFs):
1. A single linear threshold unit (perceptron) cannot compute 2-bit `XOR`.
2. Any polynomial threshold function (order-`d` perceptron) computing `n`-bit `PARITY`
   must have degree at least `n` (`deg(p) ≥ n`).

We formalize both theorems constructively over exact integers in pure Lean 4:
1. `xor2_not_ltf`: No linear threshold function `w₁ x₁ + w₂ x₂ ≥ θ` computes `XOR₂`.
2. `parity_ptf_degree_lower_bound`: For any multilinear polynomial `p` over `{-1, +1}^n`
   of degree `< n`, `∑_{x ∈ {-1,+1}^n} p(x) · ∏_{i} x_i = 0`, whereas any PTF sign-
   representing `PARITY_n` satisfies `p(x) · ∏_{i} x_i > 0` for all `x` (hence a strictly
   positive sum), yielding a contradiction. Thus every PTF for `PARITY_n` has degree `≥ n`.
-/

namespace ComplexityTheory.MinskyPapertPerceptrons

/-! ### Part 1: XOR₂ is Not a Linear Threshold Function -/

/-- **Minsky–Papert XOR Theorem (1969)**:
    No weights `w₁, w₂ : Int` and threshold `θ : Int` can separate the `1`-inputs
    `(1, 0), (0, 1)` of `XOR₂` from its `0`-inputs `(0, 0), (1, 1)`. -/
theorem xor2_not_ltf (w₁ w₂ θ : Int) :
    ¬ (0 < θ ∧ w₁ ≥ θ ∧ w₂ ≥ θ ∧ w₁ + w₂ < θ) := by
  omega

/-! ### Part 2: PARITY_n Requires PTF Degree ≥ n -/

/-- Map `Bool` to `{-1, +1}`: `false ↦ 1`, `true ↦ -1`. -/
def pmSign : Bool → Int
  | false => 1
  | true => -1

/-- Product of `pmSign (x i)` for `i : Fin n` (the `PARITY_n` character `χ_{[n]}(x)`). -/
def parityChar : {n : Nat} → (Fin n → Bool) → Int
  | 0, _ => 1
  | n + 1, x =>
    pmSign (x ⟨0, Nat.zero_lt_succ n⟩) *
    parityChar (fun i : Fin n => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

/-- Monomial character `χ_S(x) = ∏_{i ∈ S} pmSign (x i)` for a subset mask `S : Fin n → Bool`. -/
def monoChar : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Int
  | 0, _, _ => 1
  | n + 1, S, x =>
    (if S ⟨0, Nat.zero_lt_succ n⟩ then pmSign (x ⟨0, Nat.zero_lt_succ n⟩) else 1) *
    monoChar (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
             (fun i : Fin n => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

/-- Degree (Hamming weight) of a monomial mask `S : Fin n → Bool`. -/
def monoDeg : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S =>
    (if S ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
    monoDeg (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

/-- Sum of `g : (Fin n → Bool) → Int` over the entire Boolean hypercube `{0, 1}^n`. -/
def cubeSum : {n : Nat} → ((Fin n → Bool) → Int) → Int
  | 0, g => g (fun i => Fin.elim0 i)
  | n + 1, g =>
    cubeSum (fun y : Fin n → Bool =>
      g (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) +
    cubeSum (fun y : Fin n → Bool =>
      g (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩))

theorem cubeSum_add : ∀ {n : Nat} (f g : (Fin n → Bool) → Int),
    cubeSum (fun x => f x + g x) = cubeSum f + cubeSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [cubeSum]
    rw [cubeSum_add, cubeSum_add]
    omega

theorem cubeSum_const_mul : ∀ {n : Nat} (c : Int) (f : (Fin n → Bool) → Int),
    cubeSum (fun x => c * f x) = c * cubeSum f
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [cubeSum]
    rw [cubeSum_const_mul, cubeSum_const_mul, Int.mul_add]

theorem cubeSum_pos : ∀ {n : Nat} (f : (Fin n → Bool) → Int),
    (∀ x, f x > 0) → cubeSum f > 0
  | 0, f, hf => hf _
  | n + 1, f, hf => by
    simp only [cubeSum]
    have h1 := cubeSum_pos (fun y : Fin n → Bool =>
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) (fun y => hf _)
    have h2 := cubeSum_pos (fun y : Fin n → Bool =>
      f (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) (fun y => hf _)
    omega

/-- **Hypercube Orthogonality**: Every monomial `χ_S` of degree `< n` is orthogonal
    to the full parity character `χ_{[n]}` over `{0, 1}^n`. -/
theorem monoChar_ortho_parity : ∀ {n : Nat} (S : Fin n → Bool),
    monoDeg S < n →
    cubeSum (fun x => monoChar S x * parityChar x) = 0
  | 0, _, hdeg => by omega
  | n + 1, S, hdeg => by
    simp only [cubeSum, monoChar, parityChar]
    cases hS0 : S ⟨0, Nat.zero_lt_succ n⟩
    · -- Coordinate 0 is absent from `S`: `pmSign false = 1` and `pmSign true = -1` cancel!
      simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, pmSign]
      have hfun : ∀ y : Fin n → Bool, (fun i : Fin n => y ⟨i.val, i.isLt⟩) = y := fun _ => rfl
      simp only [hfun]
      have hneg : cubeSum (fun y : Fin n → Bool =>
          monoChar (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) y *
            (-1 * parityChar y)) =
          (-1) * cubeSum (fun y : Fin n → Bool =>
            monoChar (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) y *
              parityChar y) := by
        rw [← cubeSum_const_mul]
        congr 1; funext y
        simp only [Int.mul_assoc, Int.mul_comm]
      rw [hneg]
      omega
    · -- Coordinate 0 is present in `S`: `pmSign^2 = 1`, and the tail has degree `< n`.
      simp only [↓reduceIte, pmSign]
      have htail_deg : monoDeg (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) < n := by
        simp only [monoDeg, hS0, ↓reduceIte] at hdeg
        omega
      have ih := monoChar_ortho_parity
        (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) htail_deg
      have h1 : (fun y : Fin n → Bool =>
          1 * monoChar (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) y *
            (1 * parityChar y)) =
          (fun y => monoChar (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) y *
            parityChar y) := by
        funext y; simp
      have h2 : (fun y : Fin n → Bool =>
          -1 * monoChar (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) y *
            (-1 * parityChar y)) =
          (fun y => monoChar (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) y *
            parityChar y) := by
        funext y
        have : (-1 : Int) * monoChar (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) y *
            (-1 * parityChar y) =
            ((-1 : Int) * -1) * (monoChar (fun i : Fin n => S ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) y *
              parityChar y) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        rw [this]; simp
      rw [h1, h2, ih]
      omega

/-- A multilinear polynomial over `{-1, +1}^n` represented as a finite list of
    `(coefficient, monomial mask)` terms. -/
abbrev MultilinearPoly (n : Nat) := List (Int × (Fin n → Bool))

/-- Evaluate a multilinear polynomial at `x : Fin n → Bool`. -/
def evalPoly {n : Nat} : MultilinearPoly n → (Fin n → Bool) → Int
  | [], _ => 0
  | (c, S) :: rest, x => c * monoChar S x + evalPoly rest x

/-- Every term in `p` has degree `< n`. -/
def HasDegLt {n : Nat} (p : MultilinearPoly n) : Prop :=
  ∀ term ∈ p, monoDeg term.2 < n

/-- Any multilinear polynomial of degree `< n` has zero correlation with `PARITY_n`. -/
theorem poly_ortho_parity {n : Nat} (p : MultilinearPoly n) (hdeg : HasDegLt p) :
    cubeSum (fun x => evalPoly p x * parityChar x) = 0 := by
  induction p with
  | nil =>
    simp only [evalPoly, Int.zero_mul]
    have hzero : ∀ {m : Nat}, cubeSum (fun _ : Fin m → Bool => (0 : Int)) = 0 := by
      intro m; induction m with | zero => rfl | succ m ihm => simp [cubeSum, ihm]
    exact hzero
  | cons term rest ih =>
    obtain ⟨c, S⟩ := term
    have hS : monoDeg S < n := hdeg (c, S) List.mem_cons_self
    have hrest : HasDegLt rest := fun t ht => hdeg t (List.mem_cons_of_mem (c, S) ht)
    have hsplit : (fun x => evalPoly ((c, S) :: rest) x * parityChar x) =
        (fun x => c * (monoChar S x * parityChar x) + evalPoly rest x * parityChar x) := by
      funext x
      simp only [evalPoly, Int.add_mul, Int.mul_assoc]
    rw [hsplit, cubeSum_add, cubeSum_const_mul, monoChar_ortho_parity S hS, ih hrest]
    omega

/-- **Minsky–Papert PTF Degree Lower Bound (1969)**:
    No multilinear polynomial `p` of degree `< n` can sign-represent `PARITY_n`
    (i.e., satisfy `p(x) · χ_{[n]}(x) > 0` for all `x ∈ {0, 1}^n`). -/
theorem parity_ptf_degree_lower_bound {n : Nat} (p : MultilinearPoly n)
    (hdeg : HasDegLt p) :
    ¬ (∀ x : Fin n → Bool, evalPoly p x * parityChar x > 0) := by
  intro hsign
  have hpos := cubeSum_pos (fun x => evalPoly p x * parityChar x) hsign
  have hzero := poly_ortho_parity p hdeg
  omega

#print axioms xor2_not_ltf
#print axioms monoChar_ortho_parity
#print axioms parity_ptf_degree_lower_bound

end ComplexityTheory.MinskyPapertPerceptrons
