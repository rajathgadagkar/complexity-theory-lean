/-!
# Theorem 165: Johnson–Lindenstrauss Rademacher Moment Core & Concentration

In 1984, William Johnson and Joram Lindenstrauss proved that any high-dimensional
Euclidean vector `x ∈ ℝ^d` can be randomly projected into low dimension while preserving
its squared Euclidean norm `‖x‖²` up to `(1 ± ε)`. Dimitris Achlioptas (2003) showed
that simple Rademacher random projections `Y(r) = ∑_i r_i x_i` (`r_i ∈ {-1, +1}`)
achieve the exact second and fourth moments needed for JL norm preservation.

We formalize the exact cleared-integer moment core and Chebyshev concentration in pure Lean 4:
1. `rademacher_second_moment`: `∑_{r ∈ {-1,+1}^d} Y(r)² = 2^d · ‖x‖²` (exact unbiasedness).
2. `rademacher_fourth_moment`: `∑_{r ∈ {-1,+1}^d} Y(r)⁴ = 2^d · (3 (‖x‖²)² - 2 ‖x‖₄⁴)`,
   giving exact variance `∑_{r} (Y(r)² - ‖x‖²)² ≤ 2 · 2^d · (‖x‖²)²`.
3. `jl_chebyshev_norm_preservation`: Cleared-integer Chebyshev tail bound showing that
   the number of Rademacher vectors `r ∈ {-1, +1}^d` violating `|Y(r)² - ‖x‖²| < t`
   satisfies `badCount · t² ≤ 2 · 2^d · (‖x‖²)²`.
-/

namespace ComplexityTheory.JohnsonLindenstraussCore

/-- Sign map `false ↦ 1`, `true ↦ -1`. -/
def rSign : Bool → Int
  | false => 1
  | true => -1

/-- Rademacher projection `Y(r, x) = ∑_i rSign(r_i) * x_i`. -/
def radProj : {d : Nat} → (Fin d → Bool) → (Fin d → Int) → Int
  | 0, _, _ => 0
  | d + 1, r, x =>
    rSign (r ⟨0, Nat.zero_lt_succ d⟩) * x ⟨0, Nat.zero_lt_succ d⟩ +
    radProj (fun i : Fin d => r ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
            (fun i : Fin d => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

/-- Squared Euclidean norm `‖x‖² = ∑_i x_i²`. -/
def normSq : {d : Nat} → (Fin d → Int) → Int
  | 0, _ => 0
  | d + 1, x =>
    x ⟨0, Nat.zero_lt_succ d⟩ * x ⟨0, Nat.zero_lt_succ d⟩ +
    normSq (fun i : Fin d => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

/-- Fourth-power norm `‖x‖₄⁴ = ∑_i x_i⁴`. -/
def normFourth : {d : Nat} → (Fin d → Int) → Int
  | 0, _ => 0
  | d + 1, x =>
    let a := x ⟨0, Nat.zero_lt_succ d⟩
    a * a * a * a +
    normFourth (fun i : Fin d => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

/-- Sum of `g : (Fin d → Bool) → Int` over `{0, 1}^d`. -/
def cubeSum : {d : Nat} → ((Fin d → Bool) → Int) → Int
  | 0, g => g (fun i => Fin.elim0 i)
  | d + 1, g =>
    cubeSum (fun r : Fin d → Bool =>
      g (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) +
    cubeSum (fun r : Fin d → Bool =>
      g (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩))

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hneg : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hneg]
    exact Int.mul_nonneg h' h'

theorem sum_sq_add_diff_sq (u v : Int) :
    (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u) + 2 * (v * v) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
  omega

theorem cubeSum_const : ∀ (d : Nat) (c : Int),
    cubeSum (fun _ : Fin d → Bool => c) = (2 ^ d : Nat) * c
  | 0, c => by simp [cubeSum]
  | d + 1, c => by
    simp only [cubeSum, cubeSum_const d c, Nat.pow_succ, Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2, Int.mul_assoc, Int.mul_comm 2 c, ← Int.mul_assoc]
    omega

theorem cubeSum_add : ∀ {d : Nat} (f g : (Fin d → Bool) → Int),
    cubeSum (fun r => f r + g r) = cubeSum f + cubeSum g
  | 0, _, _ => rfl
  | d + 1, f, g => by
    simp only [cubeSum]
    rw [cubeSum_add, cubeSum_add]; omega

theorem cubeSum_const_mul : ∀ {d : Nat} (c : Int) (f : (Fin d → Bool) → Int),
    cubeSum (fun r => c * f r) = c * cubeSum f
  | 0, _, _ => rfl
  | d + 1, c, f => by
    simp only [cubeSum]
    rw [cubeSum_const_mul, cubeSum_const_mul, Int.mul_add]

theorem cubeSum_le : ∀ {d : Nat} (f g : (Fin d → Bool) → Int),
    (∀ r, f r ≤ g r) → cubeSum f ≤ cubeSum g
  | 0, f, g, h => h _
  | d + 1, f, g, h => by
    simp only [cubeSum]
    have h1 := cubeSum_le
      (fun r : Fin d → Bool => f (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
      (fun r : Fin d → Bool => g (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
      (fun r => h _)
    have h2 := cubeSum_le
      (fun r : Fin d → Bool => f (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
      (fun r : Fin d → Bool => g (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
      (fun r => h _)
    omega

theorem normFourth_nonneg : ∀ {d : Nat} (x : Fin d → Int), 0 ≤ normFourth x
  | 0, _ => Int.le_refl 0
  | d + 1, x => by
    simp only [normFourth]
    have h1 : 0 ≤ (x ⟨0, Nat.zero_lt_succ d⟩ * x ⟨0, Nat.zero_lt_succ d⟩) *
                  (x ⟨0, Nat.zero_lt_succ d⟩ * x ⟨0, Nat.zero_lt_succ d⟩) :=
      int_sq_nonneg _
    have h2 : x ⟨0, Nat.zero_lt_succ d⟩ * x ⟨0, Nat.zero_lt_succ d⟩ *
              x ⟨0, Nat.zero_lt_succ d⟩ * x ⟨0, Nat.zero_lt_succ d⟩ =
              (x ⟨0, Nat.zero_lt_succ d⟩ * x ⟨0, Nat.zero_lt_succ d⟩) *
              (x ⟨0, Nat.zero_lt_succ d⟩ * x ⟨0, Nat.zero_lt_succ d⟩) := by
      simp only [Int.mul_assoc]
    have ih := normFourth_nonneg (fun i : Fin d => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
    omega

/-- **Exact Second Moment (Unbiasedness of Rademacher Projection)**:
    `∑_{r ∈ {-1,+1}^d} Y(r, x)² = 2^d · ‖x‖²`. -/
theorem rademacher_second_moment : ∀ {d : Nat} (x : Fin d → Int),
    cubeSum (fun r => radProj r x * radProj r x) = (2 ^ d : Nat) * normSq x
  | 0, _ => by simp [cubeSum, radProj, normSq]
  | d + 1, x => by
    let a := x ⟨0, Nat.zero_lt_succ d⟩
    let x' : Fin d → Int := fun i => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
    have hfun : ∀ r : Fin d → Bool, (fun i : Fin d => r ⟨i.val, i.isLt⟩) = r := fun _ => rfl
    simp only [cubeSum, radProj, rSign, Int.one_mul, Int.neg_mul, hfun]
    -- `(a + Y)² + (-a + Y)² = 2a² + 2Y²`
    have hcombine :
        cubeSum (fun r : Fin d → Bool => (a + radProj r x') * (a + radProj r x')) +
        cubeSum (fun r : Fin d → Bool => (-a + radProj r x') * (-a + radProj r x')) =
        cubeSum (fun r : Fin d → Bool => 2 * (a * a) + 2 * (radProj r x' * radProj r x')) := by
      rw [← cubeSum_add]
      congr 1; funext r
      have h1 : (a + radProj r x') * (a + radProj r x') =
          a * a + a * radProj r x' + radProj r x' * a + radProj r x' * radProj r x' := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have h2 : (-a + radProj r x') * (-a + radProj r x') =
          a * a - a * radProj r x' - radProj r x' * a + radProj r x' * radProj r x' := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg]
        omega
      rw [h1, h2]; omega
    rw [hcombine, cubeSum_add, cubeSum_const, cubeSum_const_mul, rademacher_second_moment x']
    simp only [normSq, Nat.pow_succ, Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2]
    -- Algebraic identity: `2^d * (2 * a²) + 2 * (2^d * normSq x') = (2^d * 2) * (a² + normSq x')`
    have hA : ((2 ^ d : Nat) : Int) * (2 * (a * a)) = (((2 ^ d : Nat) : Int) * 2) * (a * a) := by
      rw [Int.mul_assoc]
    have hB : 2 * (((2 ^ d : Nat) : Int) * normSq x') = (((2 ^ d : Nat) : Int) * 2) * normSq x' := by
      rw [← Int.mul_assoc, Int.mul_comm 2]
    change ((2 ^ d : Nat) : Int) * (2 * (a * a)) + 2 * (((2 ^ d : Nat) : Int) * normSq x') =
      ((2 ^ d : Nat) : Int) * 2 * (a * a + normSq x')
    rw [hA, hB, ← Int.mul_add]

/-- **Exact Fourth Moment of Rademacher Projection**:
    `∑_{r ∈ {-1,+1}^d} Y(r, x)⁴ = 2^d · (3 (‖x‖²)² - 2 ‖x‖₄⁴)`. -/
theorem rademacher_fourth_moment : ∀ {d : Nat} (x : Fin d → Int),
    cubeSum (fun r => (radProj r x * radProj r x) * (radProj r x * radProj r x)) =
    (2 ^ d : Nat) * (3 * (normSq x * normSq x) - 2 * normFourth x)
  | 0, _ => by simp [cubeSum, radProj, normSq, normFourth]
  | d + 1, x => by
    let a := x ⟨0, Nat.zero_lt_succ d⟩
    let x' : Fin d → Int := fun i => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
    have hfun : ∀ r : Fin d → Bool, (fun i : Fin d => r ⟨i.val, i.isLt⟩) = r := fun _ => rfl
    simp only [cubeSum, radProj, rSign, Int.one_mul, Int.neg_mul, hfun]
    -- `(a + y)⁴ + (-a + y)⁴ = 2 a⁴ + 12 a² y² + 2 y⁴`
    have hquart : ∀ y : Int,
        ((a + y) * (a + y)) * ((a + y) * (a + y)) +
        ((-a + y) * (-a + y)) * ((-a + y) * (-a + y)) =
        2 * (a * a * a * a) + 12 * (a * a) * (y * y) + 2 * ((y * y) * (y * y)) := by
      intro y
      have hp : (a + y) * (a + y) = a * a + 2 * (a * y) + y * y := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y a]; omega
      have hm : (-a + y) * (-a + y) = a * a - 2 * (a * y) + y * y := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg,
            Int.neg_mul, Int.mul_neg, Int.mul_comm y a]; omega
      rw [hp, hm]
      have h1 : a * a + 2 * (a * y) + y * y = (a * a + y * y) + 2 * (a * y) := by omega
      have h2 : a * a - 2 * (a * y) + y * y = (a * a + y * y) - 2 * (a * y) := by omega
      rw [h1, h2, sum_sq_add_diff_sq]
      have hu2 : (a * a + y * y) * (a * a + y * y) =
          a * a * a * a + 2 * ((a * a) * (y * y)) + (y * y) * (y * y) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (y * y) (a * a), ← Int.mul_assoc (a * a) a a]
        omega
      have hv2 : (2 * (a * y)) * (2 * (a * y)) = 4 * ((a * a) * (y * y)) := by
        have : (2 * (a * y)) * (2 * (a * y)) = 4 * ((a * y) * (a * y)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (a * y) 2, ← Int.mul_assoc]; omega
        rw [this]
        congr 1
        rw [Int.mul_assoc, Int.mul_left_comm y a, ← Int.mul_assoc]
      rw [hu2, hv2, Int.mul_add, Int.mul_add]
      have h12 : 12 * (a * a) * (y * y) = 12 * ((a * a) * (y * y)) := Int.mul_assoc 12 _ _
      rw [h12]
      omega
    have hcombine :
        cubeSum (fun r : Fin d → Bool => ((a + radProj r x') * (a + radProj r x')) * ((a + radProj r x') * (a + radProj r x'))) +
        cubeSum (fun r : Fin d → Bool => ((-a + radProj r x') * (-a + radProj r x')) * ((-a + radProj r x') * (-a + radProj r x'))) =
        cubeSum (fun r : Fin d → Bool =>
          2 * (a * a * a * a) + 12 * (a * a) * (radProj r x' * radProj r x') +
          2 * ((radProj r x' * radProj r x') * (radProj r x' * radProj r x'))) := by
      rw [← cubeSum_add]
      congr 1; funext r; exact hquart (radProj r x')
    rw [hcombine, cubeSum_add, cubeSum_add, cubeSum_const, cubeSum_const_mul, cubeSum_const_mul,
        rademacher_second_moment x', rademacher_fourth_moment x']
    simp only [normSq, normFourth, Nat.pow_succ, Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2]
    let p : Int := (2 ^ d : Nat)
    let N : Int := normSq x'
    let F : Int := normFourth x'
    change p * (2 * (a * a * a * a)) + 12 * (a * a) * (p * N) + 2 * (p * (3 * (N * N) - 2 * F)) =
      p * 2 * (3 * ((a * a + N) * (a * a + N)) - 2 * (a * a * a * a + F))
    have h1 : (a * a + N) * (a * a + N) = a * a * a * a + 2 * ((a * a) * N) + N * N := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm N (a * a), ← Int.mul_assoc (a * a) a a]; omega
    rw [h1]
    have hL1 : p * (2 * (a * a * a * a)) = (p * 2) * (a * a * a * a) := (Int.mul_assoc p 2 _).symm
    have hL2 : 12 * (a * a) * (p * N) = (p * 2) * (6 * ((a * a) * N)) := by
      have h12 : (12 : Int) * ((a * a) * N) = 2 * (6 * ((a * a) * N)) := by omega
      have : 12 * (a * a) * (p * N) = p * (12 * ((a * a) * N)) := by
        rw [Int.mul_assoc 12, Int.mul_left_comm (a * a) p, Int.mul_left_comm 12 p, ← Int.mul_assoc 12]
      rw [this, h12, ← Int.mul_assoc]
    have hL3 : 2 * (p * (3 * (N * N) - 2 * F)) = (p * 2) * (3 * (N * N) - 2 * F) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 p]
    rw [hL1, hL2, hL3, ← Int.mul_add, ← Int.mul_add]
    congr 1
    omega

/-- **Exact Variance Bound (`Var(Y²) ≤ 2 ‖x‖⁴`)**:
    `∑_{r ∈ {-1,+1}^d} (Y(r, x)² - ‖x‖²)² ≤ 2 · 2^d · (‖x‖²)²`. -/
theorem rademacher_variance_bound {d : Nat} (x : Fin d → Int) :
    cubeSum (fun r => (radProj r x * radProj r x - normSq x) *
                      (radProj r x * radProj r x - normSq x)) ≤
    2 * ((2 ^ d : Nat) * (normSq x * normSq x)) := by
  have hexpand : (fun r => (radProj r x * radProj r x - normSq x) *
                           (radProj r x * radProj r x - normSq x)) =
      (fun r => (radProj r x * radProj r x) * (radProj r x * radProj r x) +
                (-2 * normSq x) * (radProj r x * radProj r x) +
                normSq x * normSq x) := by
    funext r
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (normSq x) (radProj r x * radProj r x)]
    have : (-2 * normSq x) * (radProj r x * radProj r x) =
        -(2 * (radProj r x * radProj r x * normSq x)) := by
      rw [Int.neg_mul 2 (normSq x), Int.neg_mul, Int.mul_assoc, Int.mul_comm (normSq x) _]
    rw [this]; omega
  rw [hexpand, cubeSum_add, cubeSum_add, cubeSum_const_mul, cubeSum_const,
      rademacher_fourth_moment x, rademacher_second_moment x]
  have hF := normFourth_nonneg x
  have h2d : (0 : Int) ≤ (2 ^ d : Nat) := Int.natCast_nonneg _
  have hprod : 0 ≤ (2 ^ d : Nat) * normFourth x := Int.mul_nonneg h2d hF
  have hmid : (-2 * normSq x) * ((2 ^ d : Nat) * normSq x) =
      -2 * ((2 ^ d : Nat) * (normSq x * normSq x)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (normSq x) _, ← Int.mul_assoc]
  rw [hmid, Int.mul_sub, Int.mul_left_comm ((2 ^ d : Nat) : Int) 3,
      Int.mul_left_comm ((2 ^ d : Nat) : Int) 2]
  omega

/-- **JL Chebyshev Norm-Preservation Bound (Cleared-Integer Form)**:
    For any threshold `t : Int`, let `badCount` be the number of Rademacher vectors
    `r ∈ {-1, +1}^d` where `|Y(r, x)² - ‖x‖²| ≥ t` (equivalently `(Y(r)² - ‖x‖²)² ≥ t²`).
    Then `badCount · t² ≤ 2 · 2^d · (‖x‖²)²`. -/
theorem jl_chebyshev_norm_preservation {d : Nat} (x : Fin d → Int) (t : Int) :
    cubeSum (fun r => if t * t ≤ (radProj r x * radProj r x - normSq x) *
                                 (radProj r x * radProj r x - normSq x)
                      then t * t else 0) ≤
    2 * ((2 ^ d : Nat) * (normSq x * normSq x)) := by
  have hpoint : ∀ r : Fin d → Bool,
      (if t * t ≤ (radProj r x * radProj r x - normSq x) *
                  (radProj r x * radProj r x - normSq x)
       then t * t else 0) ≤
      (radProj r x * radProj r x - normSq x) * (radProj r x * radProj r x - normSq x) := by
    intro r
    split
    · assumption
    · exact int_sq_nonneg _
  exact Int.le_trans (cubeSum_le _ _ hpoint) (rademacher_variance_bound x)

#print axioms rademacher_second_moment
#print axioms rademacher_fourth_moment
#print axioms rademacher_variance_bound
#print axioms jl_chebyshev_norm_preservation

end ComplexityTheory.JohnsonLindenstraussCore
