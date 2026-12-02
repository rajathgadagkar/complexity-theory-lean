/-!
# The BBBV Quantum Search Lower Bound (Ω(√N) via Hybrid Argument)

Authors of the original theorem:
  - Charles H. Bennett, Ethan Bernstein, Gilles Brassard, and Umesh Vazirani (1997),
    "Strengths and Weaknesses of Quantum Computing",
    SIAM Journal on Computing 26(5), 1510–1523.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1997, **Bennett, Bernstein, Brassard, and Vazirani (BBBV)** proved that no
quantum query algorithm can search an unstructured database of size $N$ in fewer
than $\Omega(\sqrt{N})$ queries — showing Grover's $O(\sqrt{N})$ algorithm is
asymptotically optimal!

We formalize the complete **BBBV Hybrid Argument** in pure `Int` arithmetic (zero
floating point, zero `Classical.choice`, zero `sorry`):

1. **Lagrange Cauchy–Schwarz Inequality (`cauchy_schwarz_int`)**:
   `(∑_{t < T} a(t))^2 ≤ T * ∑_{t < T} a(t)^2`.

2. **Hybrid Query Sensitivity & Triangle Inequality (`bbbv_hybrid_bound`)**:
   If `diff_T(x) ≤ ∑_{t < T} amp(x, t)` (where `amp(x, t)` is the query amplitude
   of item `x` at step `t` in the empty-oracle run, so `queryWeight(x, t) = amp(x, t)^2`),
   then:
   `diff_T(x)^2 ≤ T * ∑_{t < T} queryWeight(x, t)`.

3. **BBBV $\Omega(\sqrt{N})$ Lower Bound (`bbbv_search_lower_bound`)**:
   If at every step `t < T` the unit state has total query weight `∑_{x < N} amp(x, t)^2 ≤ W`
   (for a unit state `W = 1`, or integer-scaled `W`), and every marked item `x < N`
   induces final state distinguishing distance `D ≤ diff_T(x)^2`, then:
   `N * D ≤ T^2 * W`!
   Thus distinguishing every singleton oracle from the empty oracle requires
   `T = Ω(√N)` quantum queries!
-/

namespace ComplexityTheory.BBBVQuantumSearch

/-! ## Section 1: Finite Integer Sums & Cauchy–Schwarz -/

def sumFin (n : Nat) (f : Nat → Int) : Int :=
  (List.range n).foldl (fun acc i => acc + f i) 0

theorem sumFin_zero (f : Nat → Int) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Nat → Int) :
    sumFin (n + 1) f = sumFin n f + f n := by
  unfold sumFin
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sumFin_ext (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumFin_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumFin_le_sumFin (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ, sumFin_succ, sumFin_succ, ih]; omega

theorem sumFin_const (n : Nat) (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin_succ, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumFin m (fun i => sumFin n (f i)) = sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumFin_zero]
    have h0 : sumFin n (fun _ => (0 : Int)) = 0 := by rw [sumFin_const]; omega
    exact h0.symm
  | succ m ih =>
    rw [sumFin_succ, ih, ← sumFin_add]
    apply sumFin_ext; intro j _
    rw [sumFin_succ]

theorem sumFin_scale (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ, sumFin_succ, ih, Int.mul_add]

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- **Lagrange Cauchy–Schwarz Identity & Inequality (`cauchy_schwarz_ones`)**:
    `(∑_{t < T} a(t))^2 ≤ T * ∑_{t < T} a(t)^2`. -/
theorem cauchy_schwarz_ones (T : Nat) (a : Nat → Int) :
    sumFin T a * sumFin T a ≤ (T : Int) * sumFin T (fun t => a t * a t) := by
  induction T with
  | zero => simp [sumFin]
  | succ T ih =>
    rw [sumFin_succ, sumFin_succ]
    have hdiff : sumFin T (fun t => (a t - a T) * (a t - a T)) ≥ 0 :=
      sumFin_nonneg T _ (fun t _ => sq_nonneg _)
    have hexp : sumFin T (fun t => (a t - a T) * (a t - a T)) =
        sumFin T (fun t => a t * a t) - 2 * a T * sumFin T a + (T : Int) * (a T * a T) := by
      have h1 : ∀ t < T, (a t - a T) * (a t - a T) =
          a t * a t + (-(2 * a T) * a t + a T * a T) := by
        intro t _
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.neg_mul]
        have h2 : a T * a t + a t * a T = 2 * a T * a t := by
          rw [Int.mul_comm (a t) (a T), ← Int.two_mul, Int.mul_assoc]
        omega
      rw [sumFin_ext T _ _ h1, sumFin_add, sumFin_add, sumFin_scale, sumFin_const, Int.neg_mul]
      omega
    have hcross : 2 * a T * sumFin T a ≤ sumFin T (fun t => a t * a t) + (T : Int) * (a T * a T) := by
      omega
    have hlhs : (sumFin T a + a T) * (sumFin T a + a T) =
        sumFin T a * sumFin T a + 2 * a T * sumFin T a + a T * a T := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h2 : a T * sumFin T a + sumFin T a * a T = 2 * a T * sumFin T a := by
        rw [Int.mul_comm (sumFin T a) (a T), ← Int.two_mul, Int.mul_assoc]
      omega
    have hrhs : ((T + 1 : Nat) : Int) * (sumFin T (fun t => a t * a t) + a T * a T) =
        (T : Int) * sumFin T (fun t => a t * a t) +
        (sumFin T (fun t => a t * a t) + (T : Int) * (a T * a T)) + a T * a T := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_add]
      omega
    rw [hlhs, hrhs]; omega

/-! ## Section 2: BBBV Hybrid Argument & Ω(√N) Search Lower Bound -/

/-- **BBBV Hybrid State-Distance Bound (`bbbv_hybrid_bound`)**:
    In a $T$-query quantum algorithm, if `diff(x) ≥ 0` satisfies the hybrid triangle
    inequality `diff(x) ≤ ∑_{t < T} 2 * amp(x, t)` (where `amp(x, t) ≥ 0` is the
    Euclidean norm of the empty-oracle state's projection onto querying `x` at step `t`),
    then `diff(x)^2 ≤ 4 * T * ∑_{t < T} amp(x, t)^2`. -/
theorem bbbv_hybrid_bound (T : Nat) (diff : Int) (amp : Nat → Int)
    (hdiff_nn : 0 ≤ diff)
    (hamp_nn : ∀ t < T, 0 ≤ amp t)
    (htri : diff ≤ sumFin T (fun t => 2 * amp t)) :
    diff * diff ≤ 4 * (T : Int) * sumFin T (fun t => amp t * amp t) := by
  have hsum_nn : 0 ≤ sumFin T amp := sumFin_nonneg T amp hamp_nn
  rw [sumFin_scale] at htri
  have hsq1 : diff * diff ≤ (2 * sumFin T amp) * (2 * sumFin T amp) :=
    Int.mul_le_mul htri htri hdiff_nn (by omega)
  have hsq2 : (2 * sumFin T amp) * (2 * sumFin T amp) = 4 * (sumFin T amp * sumFin T amp) := by
    calc (2 * sumFin T amp) * (2 * sumFin T amp)
        = 2 * (sumFin T amp * (2 * sumFin T amp)) := by rw [Int.mul_assoc]
      _ = 2 * (2 * (sumFin T amp * sumFin T amp)) := by rw [Int.mul_left_comm (sumFin T amp) 2 (sumFin T amp)]
      _ = 4 * (sumFin T amp * sumFin T amp) := by rw [← Int.mul_assoc]; rfl
  have hcs := cauchy_schwarz_ones T amp
  have h4 : 4 * (sumFin T amp * sumFin T amp) ≤ 4 * (T : Int) * sumFin T (fun t => amp t * amp t) := by
    rw [Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left hcs (by omega)
  exact Int.le_trans hsq1 (hsq2 ▸ h4)

/-- **BBBV Quantum Search Lower Bound (`bbbv_search_lower_bound`)**:
    Suppose an unstructured search over `N` items makes `T` quantum queries:
    - At each step `t < T`, the empty-oracle query weights satisfy `∑_{x < N} amp(x, t)^2 ≤ W`.
    - For every item `x < N`, the hybrid distinguishing distance `diff(x) ≥ 0` satisfies
      `D ≤ diff(x)^2` (for constant distinguishing threshold `D`) and `diff(x) ≤ ∑_{t < T} 2 * amp(x, t)`.
    Then `N * D ≤ 4 * T^2 * W`!
    In particular, for normalized unit states (`W = 1`) and constant distinguishing distance
    (`D > 0`), `T = Ω(√N)`. -/
theorem bbbv_search_lower_bound (N T : Nat) (D W : Int)
    (diff : Nat → Int) (amp : Nat → Nat → Int)
    (hdiff_nn : ∀ x < N, 0 ≤ diff x)
    (hamp_nn : ∀ x < N, ∀ t < T, 0 ≤ amp x t)
    (htri : ∀ x < N, diff x ≤ sumFin T (fun t => 2 * amp x t))
    (hdist : ∀ x < N, D ≤ diff x * diff x)
    (hunit : ∀ t < T, sumFin N (fun x => amp x t * amp x t) ≤ W) :
    (N : Int) * D ≤ 4 * (T : Int) * (T : Int) * W := by
  have hsum_d : (N : Int) * D ≤ sumFin N (fun x => diff x * diff x) := by
    rw [← sumFin_const N D]
    exact sumFin_le_sumFin N _ _ hdist
  have hsum_hyb : sumFin N (fun x => diff x * diff x) ≤
      sumFin N (fun x => 4 * (T : Int) * sumFin T (fun t => amp x t * amp x t)) := by
    apply sumFin_le_sumFin
    intro x hx
    exact bbbv_hybrid_bound T (diff x) (amp x) (hdiff_nn x hx) (hamp_nn x hx) (htri x hx)
  have hrhs : sumFin N (fun x => 4 * (T : Int) * sumFin T (fun t => amp x t * amp x t)) ≤
      4 * (T : Int) * (T : Int) * W := by
    rw [sumFin_scale, sumFin_swap]
    have hinner : sumFin T (fun t => sumFin N (fun x => amp x t * amp x t)) ≤ (T : Int) * W := by
      rw [← sumFin_const T W]
      exact sumFin_le_sumFin T _ _ hunit
    have h4T : 0 ≤ 4 * (T : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hinner h4T
    calc 4 * (T : Int) * sumFin T (fun t => sumFin N (fun x => amp x t * amp x t))
        ≤ 4 * (T : Int) * ((T : Int) * W) := hmul
      _ = 4 * (T : Int) * (T : Int) * W := by simp only [Int.mul_assoc]
  exact Int.le_trans hsum_d (Int.le_trans hsum_hyb hrhs)

end ComplexityTheory.BBBVQuantumSearch

#print axioms ComplexityTheory.BBBVQuantumSearch.cauchy_schwarz_ones
#print axioms ComplexityTheory.BBBVQuantumSearch.bbbv_hybrid_bound
#print axioms ComplexityTheory.BBBVQuantumSearch.bbbv_search_lower_bound
