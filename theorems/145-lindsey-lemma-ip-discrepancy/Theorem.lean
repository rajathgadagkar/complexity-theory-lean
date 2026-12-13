/-
  Theorem 145: Lindsey's Lemma & Inner Product Mod 2 Discrepancy Lower Bound (1988)
  ==================================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes Lindsey's Lemma for the `2^n × 2^n` Sylvester–Hadamard matrix
  `H(x, y) = (-1)^⟨x, y⟩` and its consequence for the deterministic communication
  complexity of Inner Product Mod 2 (`IP₂`):
    1. `hadamard_orthogonality`:
       `∑_{z ∈ {0,1}^n} H(x, z) * H(y, z) = if x = y then 2^n else 0`.
    2. `lindsey_lemma_hadamard`:
       For any subsets `A, B ⊆ {0,1}^n`,
       `(∑_{x ∈ A, y ∈ B} (-1)^⟨x, y⟩)^2 ≤ 2^n * |A| * |B|`.
    3. `ip2_monochromatic_rect_bound`:
       Every monochromatic combinatorial rectangle `A × B` for `IP₂` satisfies
       `|A| * |B| ≤ 2^n`.
    4. `ip2_comm_complexity_lower_bound`:
       Any partition of `{0,1}^n × {0,1}^n` into `k` monochromatic rectangles
       for `IP₂` requires `2^n ≤ k`, proving `D(IP₂) ≥ n`.
-/

namespace ComplexityTheory.LindseyLemmaIP2

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have h2 := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at h2

/-- Sum of an integer function over the Boolean hypercube `{0, 1}^n`. -/
def cubeSum : (n : Nat) → ((Fin n → Bool) → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
    cubeSum n (fun x => f (Fin.cases false x)) +
    cubeSum n (fun x => f (Fin.cases true x))

theorem cubeSum_add : ∀ (n : Nat) (f g : (Fin n → Bool) → Int),
    cubeSum n (fun x => f x + g x) = cubeSum n f + cubeSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by simp only [cubeSum]; rw [cubeSum_add n, cubeSum_add n]; omega

theorem cubeSum_mul_const : ∀ (n : Nat) (c : Int) (f : (Fin n → Bool) → Int),
    cubeSum n (fun x => c * f x) = c * cubeSum n f
  | 0, _, _ => rfl
  | n + 1, c, f => by simp only [cubeSum]; rw [cubeSum_mul_const n, cubeSum_mul_const n, Int.mul_add]

theorem cubeSum_swap : ∀ (n m : Nat) (f : (Fin n → Bool) → (Fin m → Bool) → Int),
    cubeSum n (fun x => cubeSum m (fun y => f x y)) =
    cubeSum m (fun y => cubeSum n (fun x => f x y))
  | 0, _, _ => rfl
  | n + 1, m, f => by
    simp only [cubeSum]
    rw [cubeSum_swap n m, cubeSum_swap n m, ← cubeSum_add]

theorem cubeSum_nonneg : ∀ (n : Nat) (f : (Fin n → Bool) → Int),
    (∀ x, 0 ≤ f x) → 0 ≤ cubeSum n f
  | 0, f, hf => hf _
  | n + 1, f, hf => by
    simp only [cubeSum]
    have h1 := cubeSum_nonneg n (fun x => f (Fin.cases false x)) (fun x => hf _)
    have h2 := cubeSum_nonneg n (fun x => f (Fin.cases true x)) (fun x => hf _)
    omega

theorem cubeSum_sq_eq_zero : ∀ (n : Nat) (f : (Fin n → Bool) → Int),
    cubeSum n (fun x => f x * f x) = 0 → ∀ x, f x = 0
  | 0, f, h0, x => by
    have hx : (fun i => Fin.elim0 i) = x := by funext i; exact Fin.elim0 i
    change f (fun i => Fin.elim0 i) * f (fun i => Fin.elim0 i) = 0 at h0
    rw [hx] at h0
    exact (Int.mul_eq_zero.mp h0).elim id id
  | k + 1, f, h0, x => by
    change cubeSum k (fun y => f (Fin.cases false y) * f (Fin.cases false y)) +
      cubeSum k (fun y => f (Fin.cases true y) * f (Fin.cases true y)) = 0 at h0
    have h1 : 0 ≤ cubeSum k (fun y => f (Fin.cases false y) * f (Fin.cases false y)) :=
      cubeSum_nonneg k _ (fun y => int_sq_nonneg _)
    have h2 : 0 ≤ cubeSum k (fun y => f (Fin.cases true y) * f (Fin.cases true y)) :=
      cubeSum_nonneg k _ (fun y => int_sq_nonneg _)
    have hz1 : cubeSum k (fun y => f (Fin.cases false y) * f (Fin.cases false y)) = 0 := by omega
    have hz2 : cubeSum k (fun y => f (Fin.cases true y) * f (Fin.cases true y)) = 0 := by omega
    have heta : Fin.cases (x 0) (fun i => x i.succ) = x := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [← heta]
    cases hx0 : x 0 with
    | false => exact cubeSum_sq_eq_zero k (fun y => f (Fin.cases false y)) hz1 (fun i => x i.succ)
    | true => exact cubeSum_sq_eq_zero k (fun y => f (Fin.cases true y)) hz2 (fun i => x i.succ)

/-- Boolean-cube Cauchy–Schwarz inequality: `(∑ f g)^2 ≤ (∑ f^2) * (∑ g^2)`. -/
theorem cubeSum_cauchy_schwarz (n : Nat) (f g : (Fin n → Bool) → Int) :
    cubeSum n (fun x => f x * g x) * cubeSum n (fun x => f x * g x) ≤
    cubeSum n (fun x => f x * f x) * cubeSum n (fun x => g x * g x) := by
  let A := cubeSum n (fun x => f x * f x)
  let B := cubeSum n (fun x => g x * g x)
  let C := cubeSum n (fun x => f x * g x)
  have hA : 0 ≤ A := cubeSum_nonneg n _ (fun x => int_sq_nonneg (f x))
  by_cases hA0 : A = 0
  · have hf0 : ∀ x, f x = 0 := cubeSum_sq_eq_zero n f hA0
    have hC0 : C = 0 := by
      have hfg : (fun x => f x * g x) = (fun _ => 0) := by funext x; simp [hf0 x]
      show cubeSum n (fun x => f x * g x) = 0
      rw [hfg]; clear hA hA0 hf0 hfg A B C f g
      induction n with | zero => rfl | succ k ih => simp [cubeSum, ih]
    show C * C ≤ A * B; rw [hC0, hA0]; simp
  · have hApos : 0 < A := by omega
    have hsq : 0 ≤ cubeSum n (fun x => (A * g x - C * f x) * (A * g x - C * f x)) :=
      cubeSum_nonneg n _ (fun x => int_sq_nonneg _)
    have hexp : cubeSum n (fun x => (A * g x - C * f x) * (A * g x - C * f x)) =
        A * (A * B - C * C) := by
      have hpt : (fun x => (A * g x - C * f x) * (A * g x - C * f x)) =
          (fun x => (A * A) * (g x * g x) + ((-(2 * A * C)) * (f x * g x) + (C * C) * (f x * f x))) := by
        funext x
        have h1 : (A * g x - C * f x) * (A * g x - C * f x) =
            A * g x * (A * g x) - A * g x * (C * f x) - C * f x * (A * g x) + C * f x * (C * f x) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_sub]; omega
        have t1 : A * g x * (A * g x) = A * A * (g x * g x) := by
          rw [Int.mul_assoc, Int.mul_left_comm (g x) A (g x), ← Int.mul_assoc]
        have t2 : C * f x * (C * f x) = C * C * (f x * f x) := by
          rw [Int.mul_assoc, Int.mul_left_comm (f x) C (f x), ← Int.mul_assoc]
        have t3 : A * g x * (C * f x) = A * C * (f x * g x) := by
          rw [Int.mul_assoc, Int.mul_left_comm (g x) C (f x), Int.mul_comm (g x) (f x), ← Int.mul_assoc]
        have t4 : C * f x * (A * g x) = A * C * (f x * g x) := by
          rw [Int.mul_assoc, Int.mul_left_comm (f x) A (g x), ← Int.mul_assoc, Int.mul_comm C A]
        have t5 : 2 * A * C * (f x * g x) = A * C * (f x * g x) + A * C * (f x * g x) := by
          rw [Int.mul_assoc 2 A C, Int.two_mul, Int.add_mul]
        rw [h1, t1, t2, t3, t4, Int.neg_mul, t5]; omega
      rw [hpt, cubeSum_add, cubeSum_add, cubeSum_mul_const, cubeSum_mul_const, cubeSum_mul_const]
      change A * A * B + (-(2 * A * C) * C + C * C * A) = A * (A * B - C * C)
      rw [Int.neg_mul, Int.mul_sub, Int.mul_assoc A A B]
      have h1 : 2 * A * C * C = A * (C * C) + A * (C * C) := by
        rw [Int.mul_assoc 2 A C, Int.mul_assoc 2 (A * C) C, Int.two_mul, Int.mul_assoc A C C]
      have h2 : C * C * A = A * (C * C) := Int.mul_comm (C * C) A
      rw [h1, h2]; omega
    rw [hexp] at hsq
    show C * C ≤ A * B
    apply Classical.byContradiction
    intro hgt
    have hlt : A * B - C * C < 0 := by omega
    have hneg := Int.mul_neg_of_pos_of_neg hApos hlt
    omega

/-! ### 1. Sylvester–Hadamard Matrix & Orthogonality -/

/-- Constructive decidable equality on Boolean hypercube vectors `Fin n → Bool`. -/
instance instDecidableEqBoolVec (n : Nat) : DecidableEq (Fin n → Bool) := fun x y =>
  if h : (List.finRange n).all (fun i => x i == y i) then
    isTrue (by
      funext i
      rw [List.all_eq_true] at h
      exact beq_iff_eq.mp (h i (List.mem_finRange i)))
  else
    isFalse (by
      intro heq; apply h; rw [List.all_eq_true]
      intro i _; subst heq; exact beq_self_eq_true _)

/-- Inner Product Mod 2 as a `±1` Hadamard entry `H(x, y) = (-1)^⟨x, y⟩`. -/
def hadamard : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Int
  | 0, _, _ => 1
  | n + 1, x, y =>
    (if x 0 && y 0 then -1 else 1) * hadamard n (fun i => x i.succ) (fun i => y i.succ)

/-- **Hadamard Orthogonality Theorem**:
    `∑_{z ∈ {0,1}^n} H(x, z) * H(y, z) = if x = y then 2^n else 0`. -/
theorem hadamard_orthogonality : ∀ (n : Nat) (x y : Fin n → Bool),
    cubeSum n (fun z => hadamard n x z * hadamard n y z) =
    if x = y then (2 : Int) ^ n else 0
  | 0, x, y => by
    have hxy : x = y := by funext i; exact Fin.elim0 i
    simp [cubeSum, hadamard, hxy]
  | n + 1, x, y => by
    simp only [cubeSum, hadamard, Fin.cases_zero, Fin.cases_succ, Bool.and_false, Bool.and_true]
    let x' : Fin n → Bool := fun i => x i.succ
    let y' : Fin n → Bool := fun i => y i.succ
    have hrew1 : (fun z : Fin n → Bool =>
        (1 * hadamard n x' z) * (1 * hadamard n y' z)) =
        (fun z => hadamard n x' z * hadamard n y' z) := by
      funext z; simp [Int.one_mul]
    have hrew2 : (fun z : Fin n → Bool =>
        ((if x 0 then (-1 : Int) else 1) * hadamard n x' z) *
        ((if y 0 then (-1 : Int) else 1) * hadamard n y' z)) =
        (fun z => ((if x 0 then (-1 : Int) else 1) * (if y 0 then (-1 : Int) else 1)) *
          (hadamard n x' z * hadamard n y' z)) := by
      funext z
      rw [Int.mul_assoc, Int.mul_left_comm (hadamard n x' z), ← Int.mul_assoc]
    change cubeSum n (fun z => (1 * hadamard n x' z) * (1 * hadamard n y' z)) +
      cubeSum n (fun z => ((if x 0 then (-1 : Int) else 1) * hadamard n x' z) *
        ((if y 0 then (-1 : Int) else 1) * hadamard n y' z)) =
      if x = y then (2 : Int) ^ (n + 1) else 0
    rw [hrew1, hrew2, cubeSum_mul_const, hadamard_orthogonality n x' y']
    cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases hxy' : x' = y'
      · have hxy : x = y := by
          funext i; refine Fin.cases ?_ ?_ i
          · rw [hx0, hy0]
          · intro j; exact congrFun hxy' j
        simp only [hxy', hxy, ↓reduceIte, Int.pow_succ]
        rw [Int.mul_comm ((2 : Int) ^ n) 2, Int.two_mul]; omega
      · have hxy : x ≠ y := fun h => hxy' (by funext i; exact congrFun h i.succ)
        simp [hxy', hxy]
    · have hxy : x ≠ y := fun h => by have := congrFun h 0; rw [hx0, hy0] at this; cases this
      simp only [hxy, ↓reduceIte]
      split <;> omega
    · have hxy : x ≠ y := fun h => by have := congrFun h 0; rw [hx0, hy0] at this; cases this
      simp only [hxy, ↓reduceIte]
      split <;> omega
    · by_cases hxy' : x' = y'
      · have hxy : x = y := by
          funext i; refine Fin.cases ?_ ?_ i
          · rw [hx0, hy0]
          · intro j; exact congrFun hxy' j
        simp only [hxy', hxy, ↓reduceIte, Int.pow_succ]
        rw [Int.mul_comm ((2 : Int) ^ n) 2, Int.two_mul]; omega
      · have hxy : x ≠ y := fun h => hxy' (by funext i; exact congrFun h i.succ)
        simp [hxy', hxy]

/-! ### 2. Lindsey's Lemma (`(∑_{x ∈ A, y ∈ B} H(x, y))^2 ≤ 2^n |A| |B|`) -/

/-- Cardinality of a Boolean subset `A : (Fin n → Bool) → Bool` as an integer. -/
def subsetCard (n : Nat) (A : (Fin n → Bool) → Bool) : Int :=
  cubeSum n (fun x => if A x then 1 else 0)

/-- Signed discrepancy of a rectangle `A × B` under `IP₂`. -/
def rectDisc (n : Nat) (A B : (Fin n → Bool) → Bool) : Int :=
  cubeSum n (fun x => cubeSum n (fun y =>
    (if A x then (1 : Int) else 0) * (if B y then (1 : Int) else 0) * hadamard n x y))

/-- **Lindsey's Lemma for the Hadamard Matrix (1988)**:
    For every pair of subsets `A, B ⊆ {0,1}^n`,
    `(∑_{x ∈ A, y ∈ B} (-1)^⟨x, y⟩)^2 ≤ 2^n * |A| * |B|`. -/
theorem lindsey_lemma_hadamard (n : Nat) (A B : (Fin n → Bool) → Bool) :
    rectDisc n A B * rectDisc n A B ≤ (2 : Int) ^ n * subsetCard n A * subsetCard n B := by
  let a : (Fin n → Bool) → Int := fun x => if A x then 1 else 0
  let g : (Fin n → Bool) → Int := fun x => cubeSum n (fun y => (if B y then (1 : Int) else 0) * hadamard n x y)
  have hdisc : rectDisc n A B = cubeSum n (fun x => a x * g x) := by
    unfold rectDisc
    congr 1; funext x
    rw [← cubeSum_mul_const]
    congr 1; funext y
    rw [Int.mul_assoc]
  have ha2 : cubeSum n (fun x => a x * a x) = subsetCard n A := by
    unfold subsetCard; congr 1; funext x; dsimp only [a]; cases A x <;> rfl
  -- Compute `∑_x g(x)^2 = 2^n * |B|` via Hadamard orthogonality
  have hg2 : cubeSum n (fun x => g x * g x) = (2 : Int) ^ n * subsetCard n B := by
    have hexp : ∀ x, g x * g x = cubeSum n (fun y => cubeSum n (fun z =>
        ((if B y then (1 : Int) else 0) * (if B z then (1 : Int) else 0)) *
        (hadamard n x y * hadamard n x z))) := by
      intro x
      change g x * cubeSum n (fun z => (if B z then (1 : Int) else 0) * hadamard n x z) = _
      rw [← cubeSum_mul_const]
      rw [cubeSum_swap]
      -- Wait: `g x * ∑_z b(z) H(x,z) = ∑_z (b(z) H(x,z)) * g x = ∑_y ∑_z ...`
      have h1 : cubeSum n (fun z => g x * ((if B z then (1 : Int) else 0) * hadamard n x z)) =
          cubeSum n (fun z => cubeSum n (fun y =>
            ((if B y then (1 : Int) else 0) * (if B z then (1 : Int) else 0)) *
            (hadamard n x y * hadamard n x z))) := by
        congr 1; funext z
        rw [Int.mul_comm (g x)]
        change ((if B z then (1 : Int) else 0) * hadamard n x z) *
          cubeSum n (fun y => (if B y then (1 : Int) else 0) * hadamard n x y) = _
        rw [← cubeSum_mul_const]
        congr 1; funext y
        rw [Int.mul_assoc ((if B z then (1 : Int) else 0)), Int.mul_left_comm (hadamard n x z),
            ← Int.mul_assoc, Int.mul_comm (if B z then (1 : Int) else 0),
            Int.mul_comm (hadamard n x z)]
      rw [h1, cubeSum_swap]
    have hrew : (fun x => g x * g x) = (fun x => cubeSum n (fun y => cubeSum n (fun z =>
        ((if B y then (1 : Int) else 0) * (if B z then (1 : Int) else 0)) *
        (hadamard n x y * hadamard n x z)))) := funext hexp
    rw [hrew, cubeSum_swap]
    have hinner : ∀ y : Fin n → Bool,
        cubeSum n (fun x => cubeSum n (fun z =>
          ((if B y then (1 : Int) else 0) * (if B z then (1 : Int) else 0)) *
          (hadamard n x y * hadamard n x z))) =
        (2 : Int) ^ n * (if B y then (1 : Int) else 0) := by
      intro y
      rw [cubeSum_swap]
      have hsym : ∀ (k : Nat) (x y' : Fin k → Bool), hadamard k x y' = hadamard k y' x := by
        intro k; induction k with
        | zero => intro _ _; rfl
        | succ r ihr =>
          intro x y'; simp only [hadamard, Bool.and_comm, ihr]
      have hstep : (fun z => cubeSum n (fun x =>
          ((if B y then (1 : Int) else 0) * (if B z then (1 : Int) else 0)) *
          (hadamard n x y * hadamard n x z))) =
          (fun z => if y = z then (2 : Int) ^ n * (if B y then (1 : Int) else 0) else 0) := by
        funext z
        rw [cubeSum_mul_const]
        have hrewx : (fun x => hadamard n x y * hadamard n x z) =
            (fun x => hadamard n y x * hadamard n z x) := by
          funext x; rw [hsym n x y, hsym n x z]
        rw [hrewx, hadamard_orthogonality n y z]
        by_cases hyz : y = z
        · subst hyz; simp only [↓reduceIte]
          cases B y <;> simp [Int.mul_comm]
        · simp [hyz, Int.mul_zero]
      rw [hstep]
      -- `cubeSum n (fun z => if y = z then v else 0) = v`
      have hdelta : ∀ (k : Nat) (y0 : Fin k → Bool) (v : Int),
          cubeSum k (fun z => if y0 = z then v else 0) = v := by
        intro k; induction k with
        | zero =>
          intro y0 v; simp only [cubeSum]
          have h0 : y0 = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
          simp [h0]
        | succ r ihr =>
          intro y0 v; simp only [cubeSum]
          cases hy0 : y0 0 with
          | false =>
            have hfalse : (fun z : Fin r → Bool => if y0 = Fin.cases false z then v else 0) =
                (fun z => if (fun i => y0 i.succ) = z then v else 0) := by
              funext z
              have hiff : y0 = Fin.cases false z ↔ (fun i => y0 i.succ) = z := by
                constructor
                · intro h; funext i; exact congrFun h i.succ
                · intro h; funext i; refine Fin.cases ?_ ?_ i
                  · exact hy0
                  · intro j; exact congrFun h j
              by_cases hc : (fun i => y0 i.succ) = z
              · simp [hiff.mpr hc]
              · have hnc : y0 ≠ Fin.cases false z := fun h => hc (hiff.mp h)
                simp [hnc, hc]
            have htrue : (fun z : Fin r → Bool => if y0 = Fin.cases true z then v else 0) = (fun _ => 0) := by
              funext z
              have hne : y0 ≠ Fin.cases true z := fun h => by
                have := congrFun h 0; rw [hy0] at this; cases this
              simp [hne]
            rw [hfalse, htrue, ihr]
            have h0 : ∀ (m : Nat), cubeSum m (fun _ => 0) = 0 := by
              intro m; induction m with | zero => rfl | succ j ihj => simp [cubeSum, ihj]
            rw [h0]; omega
          | true =>
            have htrue : (fun z : Fin r → Bool => if y0 = Fin.cases true z then v else 0) =
                (fun z => if (fun i => y0 i.succ) = z then v else 0) := by
              funext z
              have hiff : y0 = Fin.cases true z ↔ (fun i => y0 i.succ) = z := by
                constructor
                · intro h; funext i; exact congrFun h i.succ
                · intro h; funext i; refine Fin.cases ?_ ?_ i
                  · exact hy0
                  · intro j; exact congrFun h j
              by_cases hc : (fun i => y0 i.succ) = z
              · simp [hiff.mpr hc]
              · have hnc : y0 ≠ Fin.cases true z := fun h => hc (hiff.mp h)
                simp [hnc, hc]
            have hfalse : (fun z : Fin r → Bool => if y0 = Fin.cases false z then v else 0) = (fun _ => 0) := by
              funext z
              have hne : y0 ≠ Fin.cases false z := fun h => by
                have := congrFun h 0; rw [hy0] at this; cases this
              simp [hne]
            rw [hfalse, htrue, ihr]
            have h0 : ∀ (m : Nat), cubeSum m (fun _ => 0) = 0 := by
              intro m; induction m with | zero => rfl | succ j ihj => simp [cubeSum, ihj]
            rw [h0]; omega
      exact hdelta n y _
    have hrewy : (fun y => cubeSum n (fun x => cubeSum n (fun z =>
        ((if B y then (1 : Int) else 0) * (if B z then (1 : Int) else 0)) *
        (hadamard n x y * hadamard n x z)))) =
        (fun y => (2 : Int) ^ n * (if B y then (1 : Int) else 0)) := funext hinner
    rw [hrewy, cubeSum_mul_const]; rfl
  have hcs := cubeSum_cauchy_schwarz n a g
  rw [← hdisc, ha2, hg2, Int.mul_left_comm (subsetCard n A) ((2 : Int) ^ n),
      ← Int.mul_assoc ((2 : Int) ^ n)] at hcs
  exact hcs

/-! ### 3. Monochromatic Rectangle Bound & `D(IP₂) ≥ n` -/

/-- **Monochromatic Rectangle Size Bound for `IP₂`**:
    If `A × B` is monochromatic for `IP₂` (i.e., `hadamard n x y = c` for all
    `x ∈ A, y ∈ B` with `c ∈ {-1, +1}`), then `|A| * |B| ≤ 2^n`. -/
theorem ip2_monochromatic_rect_bound (n : Nat) (A B : (Fin n → Bool) → Bool) (c : Int)
    (hc : c = 1 ∨ c = -1)
    (hmono : ∀ x y, A x = true → B y = true → hadamard n x y = c) :
    subsetCard n A * subsetCard n B ≤ (2 : Int) ^ n := by
  have hdisc_eq : rectDisc n A B = c * (subsetCard n A * subsetCard n B) := by
    unfold rectDisc subsetCard
    have hrew : (fun x => cubeSum n (fun y =>
        (if A x then (1 : Int) else 0) * (if B y then (1 : Int) else 0) * hadamard n x y)) =
        (fun x => (c * (if A x then (1 : Int) else 0)) * cubeSum n (fun y => if B y then 1 else 0)) := by
      funext x
      rw [← cubeSum_mul_const]
      congr 1; funext y
      cases hAx : A x <;> cases hBy : B y
      · simp [Int.mul_zero]
      · simp [Int.mul_zero]
      · simp [Int.mul_zero]
      · simp only [↓reduceIte, Int.mul_one, Int.one_mul, hmono x y hAx hBy]
    rw [hrew]
    have hpull : ∀ (k : Nat) (f : (Fin k → Bool) → Int) (v : Int),
        cubeSum k (fun x => f x * v) = cubeSum k f * v := by
      intro k f v; induction k with
      | zero => rfl
      | succ r ihr => simp only [cubeSum, ihr, Int.add_mul]
    rw [hpull, cubeSum_mul_const, Int.mul_assoc]
  have hlind := lindsey_lemma_hadamard n A B
  rw [hdisc_eq] at hlind
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> decide
  have hlhs : (c * (subsetCard n A * subsetCard n B)) * (c * (subsetCard n A * subsetCard n B)) =
      (subsetCard n A * subsetCard n B) * (subsetCard n A * subsetCard n B) := by
    rw [Int.mul_assoc c, Int.mul_left_comm (subsetCard n A * subsetCard n B) c,
        ← Int.mul_assoc c c, hc2, Int.one_mul]
  rw [hlhs, Int.mul_assoc ((2 : Int) ^ n)] at hlind
  have hA_nn : 0 ≤ subsetCard n A := cubeSum_nonneg n _ (fun x => by cases A x <;> decide)
  have hB_nn : 0 ≤ subsetCard n B := cubeSum_nonneg n _ (fun y => by cases B y <;> decide)
  have hAB_nn : 0 ≤ subsetCard n A * subsetCard n B := Int.mul_nonneg hA_nn hB_nn
  by_cases h0 : subsetCard n A * subsetCard n B = 0
  · rw [h0]
    clear h0 hlind hlhs hdisc_eq hmono hc hc2 hA_nn hB_nn hAB_nn A B c
    induction n with
    | zero => decide
    | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih (by decide)
  · have hpos : 0 < subsetCard n A * subsetCard n B := by omega
    apply Classical.byContradiction
    intro hgt
    have hlt : (2 : Int) ^ n < subsetCard n A * subsetCard n B := by omega
    have hstrict := Int.mul_lt_mul_of_pos_right hlt hpos
    omega

/-- **Communication Complexity Lower Bound (`D(IP₂) ≥ n`)**:
    If `k` monochromatic rectangles cover all `2^(2n)` inputs of `IP₂` (so the sum
    of their sizes is at least `2^(2n)`), then `2^n ≤ k`. -/
theorem ip2_comm_complexity_lower_bound (n k : Nat)
    (rects : Fin k → ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool))
    (hmono : ∀ i : Fin k, ∃ c : Int, (c = 1 ∨ c = -1) ∧
      ∀ x y, (rects i).1 x = true → (rects i).2 y = true → hadamard n x y = c)
    (hcover : (2 : Int) ^ n * (2 : Int) ^ n ≤
      (List.finRange k).foldl (fun acc i => acc + subsetCard n (rects i).1 * subsetCard n (rects i).2) 0) :
    (2 : Int) ^ n ≤ (k : Int) := by
  have hsum_le : (List.finRange k).foldl
      (fun acc i => acc + subsetCard n (rects i).1 * subsetCard n (rects i).2) 0 ≤
      (k : Int) * (2 : Int) ^ n := by
    have aux : ∀ (l : List (Fin k)) (a : Int),
        l.foldl (fun acc i => acc + subsetCard n (rects i).1 * subsetCard n (rects i).2) a ≤
        a + (l.length : Int) * (2 : Int) ^ n := by
      intro l; induction l with
      | nil => intro a; simp
      | cons i rest ih =>
        intro a; simp only [List.foldl_cons, List.length_cons]
        obtain ⟨c, hc, hm⟩ := hmono i
        have hbi := ip2_monochromatic_rect_bound n (rects i).1 (rects i).2 c hc hm
        have hrec := ih (a + subsetCard n (rects i).1 * subsetCard n (rects i).2)
        have hcast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
        rw [hcast, Int.add_mul, Int.one_mul]
        omega
    simpa [List.length_finRange] using aux (List.finRange k) 0
  have hcomb := Int.le_trans hcover hsum_le
  have h2pos : (0 : Int) < (2 : Int) ^ n := by
    clear hcomb hsum_le hcover hmono rects k
    induction n with
    | zero => decide
    | succ r ih => rw [Int.pow_succ]; exact Int.mul_pos ih (by decide)
  apply Classical.byContradiction
  intro hlt
  have hstrict : (k : Int) < (2 : Int) ^ n := by omega
  have hbad := Int.mul_lt_mul_of_pos_right hstrict h2pos
  omega

#print axioms hadamard_orthogonality
#print axioms lindsey_lemma_hadamard
#print axioms ip2_monochromatic_rect_bound
#print axioms ip2_comm_complexity_lower_bound

end ComplexityTheory.LindseyLemmaIP2
