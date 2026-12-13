/-
  Theorem 135: Bonami–Beckner (2,4)-Hypercontractivity Inequality (1970 / 1975)
  =============================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Proves the exact Bonami–Beckner (2,4)-Hypercontractivity Inequality for every
  degree-`d` multilinear polynomial `f : (Fin n → Bool) → Int` over `{-1, +1}^n`
  with cleared denominators (zero reals, zero square roots):
      `2^n * ∑_{x ∈ {0,1}^n} f(x)^4 ≤ 9^d * (∑_{x ∈ {0,1}^n} f(x)^2)^2`
  which is identically `E[f^4] ≤ 9^d * (E[f^2])^2` (i.e., `‖f‖_4 ≤ 3^(d/2) ‖f‖_2`).
-/

namespace ComplexityTheory.BonamiBecknerHypercontractivity

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have h2 := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2

theorem int_pow2 (a : Int) : a ^ 2 = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem int_pow4 (a : Int) : a ^ 4 = a ^ 2 * a ^ 2 := by
  rw [int_pow2, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
    Int.mul_assoc]

/-- Sum of an integer function over all `2^n` Boolean inputs `Fin n → Bool`. -/
def cubeSum : (n : Nat) → ((Fin n → Bool) → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
    cubeSum n (fun x => f (Fin.cases false x)) +
    cubeSum n (fun x => f (Fin.cases true x))

theorem cubeSum_add : ∀ (n : Nat) (f g : (Fin n → Bool) → Int),
    cubeSum n (fun x => f x + g x) = cubeSum n f + cubeSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [cubeSum]
    rw [cubeSum_add n, cubeSum_add n]
    omega

theorem cubeSum_mul_const : ∀ (n : Nat) (c : Int) (f : (Fin n → Bool) → Int),
    cubeSum n (fun x => c * f x) = c * cubeSum n f
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [cubeSum]
    rw [cubeSum_mul_const n, cubeSum_mul_const n, Int.mul_add]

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
      funext i; refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    rw [← heta]
    cases hx0 : x 0 with
    | false => exact cubeSum_sq_eq_zero k (fun y => f (Fin.cases false y)) hz1 (fun i => x i.succ)
    | true => exact cubeSum_sq_eq_zero k (fun y => f (Fin.cases true y)) hz2 (fun i => x i.succ)

/-- Discrete Cauchy–Schwarz inequality over the Boolean cube `{-1, 1}^n`:
    `(∑ f(x) g(x))^2 ≤ (∑ f(x)^2) * (∑ g(x)^2)`. -/
theorem cubeSum_cauchy_schwarz (n : Nat) (f g : (Fin n → Bool) → Int) :
    (cubeSum n (fun x => f x * g x)) ^ 2 ≤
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
      rw [hfg]
      clear hA hA0 hf0 hfg A B C f g
      induction n with
      | zero => rfl
      | succ k ih => simp [cubeSum, ih]
    show C ^ 2 ≤ A * B
    rw [hC0, hA0]; simp
  · have hApos : 0 < A := by omega
    have hsq : 0 ≤ cubeSum n (fun x => (A * g x - C * f x) * (A * g x - C * f x)) :=
      cubeSum_nonneg n _ (fun x => int_sq_nonneg _)
    have hexp : cubeSum n (fun x => (A * g x - C * f x) * (A * g x - C * f x)) =
        A * A * B - 2 * A * C * C + C * C * A := by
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
        rw [h1, t1, t2, t3, t4]
        have t5 : 2 * A * C * (f x * g x) = A * C * (f x * g x) + A * C * (f x * g x) := by
          rw [Int.mul_assoc 2 A C, Int.two_mul, Int.add_mul]
        rw [Int.neg_mul, t5]; omega
      rw [hpt, cubeSum_add, cubeSum_add, cubeSum_mul_const, cubeSum_mul_const, cubeSum_mul_const]
      change A * A * B + (-(2 * A * C) * C + C * C * A) = A * A * B - 2 * A * C * C + C * C * A
      rw [Int.neg_mul]; omega
    have hcomb : 0 ≤ A * (A * B - C * C) := by
      have heq : A * A * B - 2 * A * C * C + C * C * A = A * (A * B - C * C) := by
        rw [Int.mul_sub, Int.mul_assoc A A B]
        have h1 : 2 * A * C * C = A * (C * C) + A * (C * C) := by
          rw [Int.mul_assoc 2 A C, Int.mul_assoc 2 (A * C) C, Int.two_mul, Int.mul_assoc A C C]
        have h2 : C * C * A = A * (C * C) := Int.mul_comm (C * C) A
        rw [h1, h2]; omega
      rw [← heq, ← hexp]; exact hsq
    have hle : 0 ≤ A * B - C * C := by
      apply Classical.byContradiction
      intro hneg
      have hlt : A * B - C * C < 0 := by omega
      have hmul_neg : A * (A * B - C * C) < 0 := Int.mul_neg_of_pos_of_neg hApos hlt
      omega
    show C ^ 2 ≤ A * B
    rw [int_pow2]; omega

/-- Inductive characterization of `HasDeg d f`: `f : (Fin n → Bool) → Int` has
    Fourier / multilinear degree at most `d`. -/
inductive HasDeg : (n : Nat) → Nat → ((Fin n → Bool) → Int) → Prop where
  | const (n d : Nat) (c : Int) : HasDeg n d (fun _ => c)
  | zero_dim (d : Nat) (f : (Fin 0 → Bool) → Int) : HasDeg 0 d f
  | split_zero {n : Nat} (g : (Fin n → Bool) → Int) :
      HasDeg n 0 g →
      HasDeg (n + 1) 0 (fun x => g (fun i => x i.succ))
  | split_succ {n d : Nat} (g h : (Fin n → Bool) → Int) :
      HasDeg n (d + 1) g →
      HasDeg n d h →
      HasDeg (n + 1) (d + 1)
        (fun x => g (fun i => x i.succ) + (if x 0 then 1 else -1) * h (fun i => x i.succ))

theorem int_le_of_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  apply Classical.byContradiction
  intro hgt
  have hlt : b < a := by omega
  have h1 : b * b ≤ b * a := Int.mul_le_mul_of_nonneg_left (by omega) hb
  have h2 : b * a < a * a := Int.mul_lt_mul_of_pos_right hlt (by omega)
  rw [int_pow2 a, int_pow2 b] at hsq
  omega

/-- **Bonami–Beckner (2,4)-Hypercontractivity Inequality (1970 / 1975)**:
    For every degree-`d` multilinear polynomial `f` on the Boolean cube `{-1, +1}^n`,
    `2^n * ∑_x f(x)^4 ≤ 9^d * (∑_x f(x)^2)^2` (equivalently, `E[f^4] ≤ 9^d * E[f^2]^2`). -/
theorem bonami_beckner_2_4 {n d : Nat} {f : (Fin n → Bool) → Int}
    (hdeg : HasDeg n d f) :
    (2 : Int) ^ n * cubeSum n (fun x => f x ^ 4) ≤
    (9 : Int) ^ d * (cubeSum n (fun x => f x ^ 2)) ^ 2 := by
  induction hdeg with
  | const m d c =>
    have hconst : ∀ (k : Nat) (v : Int), cubeSum k (fun _ => v) = (2 : Int) ^ k * v := by
      intro k v; induction k with
      | zero => simp [cubeSum]
      | succ k ih =>
        simp only [cubeSum, ih, Int.pow_succ]
        rw [Int.mul_comm ((2 : Int) ^ k) 2, Int.mul_assoc, Int.two_mul]
    rw [hconst m (c ^ 4), hconst m (c ^ 2)]
    have h9 : (1 : Int) ≤ (9 : Int) ^ d := by
      induction d with | zero => decide | succ k ih => rw [Int.pow_succ]; omega
    have hlhs : (2 : Int) ^ m * ((2 : Int) ^ m * c ^ 4) = ((2 : Int) ^ m * c ^ 2) ^ 2 := by
      rw [int_pow2 ((2 : Int) ^ m * c ^ 2), int_pow4 c]
      rw [Int.mul_assoc ((2 : Int) ^ m), Int.mul_left_comm ((2 : Int) ^ m) (c ^ 2), ← Int.mul_assoc]
    rw [hlhs]
    have hsq : 0 ≤ ((2 : Int) ^ m * c ^ 2) ^ 2 := by rw [int_pow2]; exact int_sq_nonneg _
    have hle := Int.mul_le_mul_of_nonneg_right h9 hsq
    simpa [Int.one_mul] using hle
  | zero_dim d f =>
    simp only [cubeSum, Int.pow_zero, Int.one_mul]
    let v := f (fun i => Fin.elim0 i)
    change v ^ 4 ≤ (9 : Int) ^ d * (v ^ 2) ^ 2
    have h9 : (1 : Int) ≤ (9 : Int) ^ d := by
      induction d with | zero => decide | succ k ih => rw [Int.pow_succ]; omega
    rw [int_pow4 v, ← int_pow2 (v ^ 2)]
    have hsq : 0 ≤ (v ^ 2) ^ 2 := by rw [int_pow2]; exact int_sq_nonneg _
    have hle := Int.mul_le_mul_of_nonneg_right h9 hsq
    simpa [Int.one_mul] using hle
  | @split_zero m g _ ihg =>
    simp only [cubeSum, Fin.cases_succ, Int.pow_zero, Int.one_mul] at ihg ⊢
    have h2m : (2 : Int) ^ (m + 1) = 2 * (2 : Int) ^ m := by rw [Int.pow_succ, Int.mul_comm]
    rw [h2m]
    have hsq : (cubeSum m (fun x => g x ^ 2) + cubeSum m (fun x => g x ^ 2)) ^ 2 =
        4 * (cubeSum m (fun x => g x ^ 2)) ^ 2 := by
      have hadd : cubeSum m (fun x => g x ^ 2) + cubeSum m (fun x => g x ^ 2) =
          2 * cubeSum m (fun x => g x ^ 2) := (Int.two_mul _).symm
      rw [hadd, int_pow2, int_pow2]
      rw [Int.mul_assoc, Int.mul_left_comm (cubeSum m _) 2, ← Int.mul_assoc]; rfl
    rw [hsq, ← Int.two_mul (cubeSum m (fun x => g x ^ 4))]
    have hlhs : 2 * (2 : Int) ^ m * (2 * cubeSum m (fun x => g x ^ 4)) =
        4 * ((2 : Int) ^ m * cubeSum m (fun x => g x ^ 4)) := by
      rw [Int.mul_assoc 2 ((2 : Int) ^ m), Int.mul_left_comm ((2 : Int) ^ m) 2, ← Int.mul_assoc]; rfl
    rw [hlhs]
    exact Int.mul_le_mul_of_nonneg_left ihg (by decide)
  | @split_succ m d g h _ _ ihg ihh =>
    let U := cubeSum m (fun x => g x ^ 2)
    let V := cubeSum m (fun x => h x ^ 2)
    let A := (2 : Int) ^ m * cubeSum m (fun x => g x ^ 4)
    let B := (2 : Int) ^ m * cubeSum m (fun x => h x ^ 4)
    let C := (2 : Int) ^ m * cubeSum m (fun x => g x ^ 2 * h x ^ 2)
    have int_pow_nn : ∀ (b : Int) (k : Nat), 0 ≤ b → 0 ≤ b ^ k := by
      intro b k hb; induction k with | zero => rw [Int.pow_zero]; decide | succ j ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hb
    have h2m_nn : 0 ≤ (2 : Int) ^ m := int_pow_nn 2 m (by decide)
    have hU : 0 ≤ U := cubeSum_nonneg m _ (fun x => by rw [int_pow2]; exact int_sq_nonneg _)
    have hV : 0 ≤ V := cubeSum_nonneg m _ (fun x => by rw [int_pow2]; exact int_sq_nonneg _)
    have hC : 0 ≤ C := Int.mul_nonneg h2m_nn (cubeSum_nonneg m _ (fun x => Int.mul_nonneg
      (by rw [int_pow2]; exact int_sq_nonneg _) (by rw [int_pow2]; exact int_sq_nonneg _)))
    have hS2 : cubeSum (m + 1) (fun x =>
        (g (fun i => x i.succ) + (if x 0 then 1 else -1) * h (fun i => x i.succ)) ^ 2) =
        2 * (U + V) := by
      simp only [cubeSum, Fin.cases_zero, Fin.cases_succ, Bool.false_eq_true, ↓reduceIte]
      have hcomb : cubeSum m (fun x => (g x + -1 * h x) ^ 2) +
          cubeSum m (fun x => (g x + 1 * h x) ^ 2) =
          cubeSum m (fun x => 2 * g x ^ 2 + 2 * h x ^ 2) := by
        rw [← cubeSum_add]
        congr 1; funext x
        rw [int_pow2, int_pow2, int_pow2, int_pow2, Int.one_mul, Int.neg_mul, Int.one_mul]
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
        rw [Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      rw [hcomb, cubeSum_add, cubeSum_mul_const, cubeSum_mul_const, Int.mul_add]
    have hS4 : cubeSum (m + 1) (fun x =>
        (g (fun i => x i.succ) + (if x 0 then 1 else -1) * h (fun i => x i.succ)) ^ 4) =
        2 * (cubeSum m (fun x => g x ^ 4) + 6 * cubeSum m (fun x => g x ^ 2 * h x ^ 2) +
          cubeSum m (fun x => h x ^ 4)) := by
      simp only [cubeSum, Fin.cases_zero, Fin.cases_succ, Bool.false_eq_true, ↓reduceIte]
      have hcomb : cubeSum m (fun x => (g x + -1 * h x) ^ 4) +
          cubeSum m (fun x => (g x + 1 * h x) ^ 4) =
          cubeSum m (fun x => 2 * g x ^ 4 + (12 * (g x ^ 2 * h x ^ 2) + 2 * h x ^ 4)) := by
        rw [← cubeSum_add]
        congr 1; funext x
        let a := g x
        let b := h x
        change (a + -1 * b) ^ 4 + (a + 1 * b) ^ 4 = 2 * a ^ 4 + (12 * (a ^ 2 * b ^ 2) + 2 * b ^ 4)
        have hminus : (a + -1 * b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by
          rw [int_pow2, int_pow2, int_pow2, Int.neg_mul, Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_add]
          rw [Int.neg_mul, Int.mul_neg, Int.neg_mul_neg, Int.mul_comm b a]; omega
        have hplus : (a + 1 * b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by
          rw [int_pow2, int_pow2, int_pow2, Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
        rw [int_pow4 (a + -1 * b), int_pow4 (a + 1 * b), hminus, hplus]
        have hsqdiff : ∀ p q : Int, (p - q) * (p - q) + (p + q) * (p + q) = 2 * (p * p) + 2 * (q * q) := by
          intro p q
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]
          omega
        rw [hsqdiff (a ^ 2 + b ^ 2) (2 * (a * b))]
        have h1 : (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) = a ^ 4 + b ^ 4 + 2 * (a ^ 2 * b ^ 2) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, int_pow4 a, int_pow4 b, Int.mul_comm (b ^ 2) (a ^ 2)]; omega
        have h2 : (2 * (a * b)) * (2 * (a * b)) = 4 * (a ^ 2 * b ^ 2) := by
          rw [Int.mul_assoc 2, Int.mul_left_comm (a * b) 2, ← Int.mul_assoc 2 2]
          have h3 : (a * b) * (a * b) = a ^ 2 * b ^ 2 := by
            rw [int_pow2 a, int_pow2 b, Int.mul_assoc a b, Int.mul_left_comm b a b, ← Int.mul_assoc a a]
          rw [h3]; rfl
        rw [h1, h2]; omega
      rw [hcomb, cubeSum_add, cubeSum_add, cubeSum_mul_const, cubeSum_mul_const, cubeSum_mul_const]
      omega
    have hCS : C ^ 2 ≤ A * B := by
      have hraw := cubeSum_cauchy_schwarz m (fun x => g x ^ 2) (fun x => h x ^ 2)
      have hg4 : (fun x => g x ^ 2 * g x ^ 2) = (fun x => g x ^ 4) := by funext x; exact (int_pow4 (g x)).symm
      have hh4 : (fun x => h x ^ 2 * h x ^ 2) = (fun x => h x ^ 4) := by funext x; exact (int_pow4 (h x)).symm
      rw [hg4, hh4] at hraw
      have hmul := Int.mul_le_mul_of_nonneg_left hraw (int_sq_nonneg ((2 : Int) ^ m))
      have hC2 : C ^ 2 = ((2 : Int) ^ m * (2 : Int) ^ m) * (cubeSum m (fun x => g x ^ 2 * h x ^ 2)) ^ 2 := by
        show ((2 : Int) ^ m * cubeSum m (fun x => g x ^ 2 * h x ^ 2)) ^ 2 = _
        rw [int_pow2, int_pow2, Int.mul_assoc, Int.mul_left_comm (cubeSum m _) ((2 : Int) ^ m), ← Int.mul_assoc]
      have hAB : A * B = ((2 : Int) ^ m * (2 : Int) ^ m) *
          (cubeSum m (fun x => g x ^ 4) * cubeSum m (fun x => h x ^ 4)) := by
        show ((2 : Int) ^ m * cubeSum m (fun x => g x ^ 4)) * ((2 : Int) ^ m * cubeSum m (fun x => h x ^ 4)) = _
        rw [Int.mul_assoc, Int.mul_left_comm (cubeSum m _) ((2 : Int) ^ m), ← Int.mul_assoc]
      rw [hC2, hAB]; exact hmul
    have hB_nn : 0 ≤ B := Int.mul_nonneg h2m_nn (cubeSum_nonneg m _ (fun x => by
      rw [int_pow4]; exact int_sq_nonneg _))
    have h9d_nn : 0 ≤ (9 : Int) ^ d := int_pow_nn 9 d (by decide)
    have hAB_bound : A * B ≤ (3 * (9 : Int) ^ d * U * V) ^ 2 := by
      have h1 : A * B ≤ ((9 : Int) ^ (d + 1) * U ^ 2) * ((9 : Int) ^ d * V ^ 2) :=
        Int.mul_le_mul ihg ihh hB_nn (Int.mul_nonneg (by rw [Int.pow_succ]; omega)
          (by rw [int_pow2]; exact int_sq_nonneg _))
      have heq : ((9 : Int) ^ (d + 1) * U ^ 2) * ((9 : Int) ^ d * V ^ 2) =
          (3 * (9 : Int) ^ d * U * V) ^ 2 := by
        rw [int_pow2 U, int_pow2 V, int_pow2 (3 * (9 : Int) ^ d * U * V), Int.pow_succ]
        have lhs_eq : ((9 : Int) ^ d * 9 * (U * U)) * ((9 : Int) ^ d * (V * V)) =
            (9 * ((9 : Int) ^ d * (9 : Int) ^ d)) * ((U * U) * (V * V)) := by
          rw [Int.mul_assoc ((9 : Int) ^ d * 9), Int.mul_left_comm (U * U) ((9 : Int) ^ d)]
          rw [← Int.mul_assoc ((9 : Int) ^ d * 9) ((9 : Int) ^ d)]
          rw [Int.mul_comm ((9 : Int) ^ d) 9, Int.mul_assoc 9 ((9 : Int) ^ d) ((9 : Int) ^ d)]
        have rhs_eq : (3 * (9 : Int) ^ d * U * V) * (3 * (9 : Int) ^ d * U * V) =
            (9 * ((9 : Int) ^ d * (9 : Int) ^ d)) * ((U * U) * (V * V)) := by
          have p1 : 3 * (9 : Int) ^ d * U * V = (3 * (9 : Int) ^ d) * (U * V) :=
            Int.mul_assoc (3 * (9 : Int) ^ d) U V
          rw [p1, Int.mul_assoc (3 * (9 : Int) ^ d) (U * V), Int.mul_left_comm (U * V) (3 * (9 : Int) ^ d)]
          rw [← Int.mul_assoc (3 * (9 : Int) ^ d) (3 * (9 : Int) ^ d)]
          have p2 : (3 * (9 : Int) ^ d) * (3 * (9 : Int) ^ d) = 9 * ((9 : Int) ^ d * (9 : Int) ^ d) := by
            rw [Int.mul_assoc 3, Int.mul_left_comm ((9 : Int) ^ d) 3, ← Int.mul_assoc 3 3]; rfl
          have p3 : (U * V) * (U * V) = (U * U) * (V * V) := by
            rw [Int.mul_assoc U V, Int.mul_left_comm V U V, ← Int.mul_assoc U U]
          rw [p2, p3]
        rw [lhs_eq, rhs_eq]
      rw [← heq]; exact h1
    have hC_bound : C ≤ 3 * (9 : Int) ^ d * U * V :=
      int_le_of_sq_le_sq hC
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) h9d_nn) hU) hV)
        (Int.le_trans hCS hAB_bound)
    have h6C : 6 * C ≤ 2 * (9 : Int) ^ (d + 1) * (U * V) := by
      have h1 : 6 * C ≤ 6 * (3 * (9 : Int) ^ d * U * V) :=
        Int.mul_le_mul_of_nonneg_left hC_bound (by decide)
      have h2 : 6 * (3 * (9 : Int) ^ d * U * V) = 2 * (9 : Int) ^ (d + 1) * (U * V) := by
        rw [Int.pow_succ, Int.mul_assoc 3 ((9 : Int) ^ d) U, Int.mul_assoc 3 ((9 : Int) ^ d * U) V]
        rw [Int.mul_assoc ((9 : Int) ^ d) U V, ← Int.mul_assoc 6 3]
        rw [Int.mul_comm ((9 : Int) ^ d) 9, ← Int.mul_assoc 2 9, Int.mul_assoc (2 * 9) ((9 : Int) ^ d) (U * V)]
        rfl
      rw [← h2]; exact h1
    have hB_le : B ≤ (9 : Int) ^ (d + 1) * V ^ 2 := by
      have hV2 : 0 ≤ V ^ 2 := by rw [int_pow2]; exact int_sq_nonneg _
      have h9le : (9 : Int) ^ d ≤ (9 : Int) ^ (d + 1) := by rw [Int.pow_succ]; omega
      exact Int.le_trans ihh (Int.mul_le_mul_of_nonneg_right h9le hV2)
    have hmain : A + 6 * C + B ≤ (9 : Int) ^ (d + 1) * (U + V) ^ 2 := by
      have hUV : (9 : Int) ^ (d + 1) * (U + V) ^ 2 =
          (9 : Int) ^ (d + 1) * U ^ 2 + 2 * (9 : Int) ^ (d + 1) * (U * V) + (9 : Int) ^ (d + 1) * V ^ 2 := by
        have hsqUV : (U + V) * (U + V) = U * U + 2 * (U * V) + V * V := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm V U]; omega
        rw [int_pow2 (U + V), int_pow2 U, int_pow2 V, hsqUV, Int.mul_add, Int.mul_add,
          Int.mul_left_comm ((9 : Int) ^ (d + 1)) 2, ← Int.mul_assoc 2 ((9 : Int) ^ (d + 1)) (U * V)]
      have hA_le : A ≤ (9 : Int) ^ (d + 1) * U ^ 2 := ihg
      rw [hUV]
      omega
    rw [hS2, hS4]
    have h2m1 : (2 : Int) ^ (m + 1) = 2 * (2 : Int) ^ m := by rw [Int.pow_succ, Int.mul_comm]
    rw [h2m1]
    have hlhs : 2 * (2 : Int) ^ m * (2 * (cubeSum m (fun x => g x ^ 4) +
        6 * cubeSum m (fun x => g x ^ 2 * h x ^ 2) + cubeSum m (fun x => h x ^ 4))) =
        4 * (A + 6 * C + B) := by
      show 2 * (2 : Int) ^ m * (2 * (cubeSum m (fun x => g x ^ 4) +
        6 * cubeSum m (fun x => g x ^ 2 * h x ^ 2) + cubeSum m (fun x => h x ^ 4))) =
        4 * ((2 : Int) ^ m * cubeSum m (fun x => g x ^ 4) +
        6 * ((2 : Int) ^ m * cubeSum m (fun x => g x ^ 2 * h x ^ 2)) +
        (2 : Int) ^ m * cubeSum m (fun x => h x ^ 4))
      have hdist : (2 : Int) ^ m * (cubeSum m (fun x => g x ^ 4) +
          6 * cubeSum m (fun x => g x ^ 2 * h x ^ 2) + cubeSum m (fun x => h x ^ 4)) =
          (2 : Int) ^ m * cubeSum m (fun x => g x ^ 4) +
          6 * ((2 : Int) ^ m * cubeSum m (fun x => g x ^ 2 * h x ^ 2)) +
          (2 : Int) ^ m * cubeSum m (fun x => h x ^ 4) := by
        rw [Int.mul_add, Int.mul_add, Int.mul_left_comm ((2 : Int) ^ m) 6]
      rw [← hdist, Int.mul_assoc 2 ((2 : Int) ^ m), Int.mul_left_comm ((2 : Int) ^ m) 2, ← Int.mul_assoc 2 2]
      rfl
    have hrhs : (9 : Int) ^ (d + 1) * (2 * (U + V)) ^ 2 =
        4 * ((9 : Int) ^ (d + 1) * (U + V) ^ 2) := by
      rw [int_pow2 (2 * (U + V)), int_pow2 (U + V)]
      rw [Int.mul_assoc 2 (U + V), Int.mul_left_comm (U + V) 2, ← Int.mul_assoc 2 2]
      rw [Int.mul_left_comm ((9 : Int) ^ (d + 1)) (2 * 2)]; rfl
    rw [hlhs, hrhs]
    exact Int.mul_le_mul_of_nonneg_left hmain (by decide)

#print axioms cubeSum_cauchy_schwarz
#print axioms bonami_beckner_2_4

end ComplexityTheory.BonamiBecknerHypercontractivity
