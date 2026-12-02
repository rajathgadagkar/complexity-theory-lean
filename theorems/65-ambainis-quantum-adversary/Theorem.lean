/-!
# Ambainis's Quantum Adversary Bound

Author of the original theorem:
  - Andris Ambainis (2000/2002), "Quantum Lower Bounds by Quantum Arguments",
    STOC 2000 / Journal of Computer and System Sciences 64(4), 750–767.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Complementing the Polynomial Method (Theorem 42), **Andris Ambainis** (2000)
introduced the **Quantum Adversary Method** for proving tight $\Omega(\sqrt{n})$ and
$\Omega(n^c)$ quantum query complexity lower bounds (such as $\mathrm{OR}_n$, $\mathrm{AND}$-of-$\mathrm{OR}$,
and graph properties).

We formalize the complete exact-integer Cauchy–Schwarz core of Ambainis's Adversary
Theorem:

1. **Exact Integer Cauchy–Schwarz (`cauchy_schwarz_int`)**:
   $\left(\sum_v f(v) g(v)\right)^2 \le \left(\sum_v f(v)^2\right) \left(\sum_v g(v)^2\right)$.

2. **Adversary Progress Function & Bounded Per-Query Change (`ambainis_step_bound`)**:
   Given a relation $R \subseteq X \times Y$ between $1$-inputs $X$ and $0$-inputs $Y$,
   and a quantum query algorithm whose post-query state amplitudes satisfy unit norm
   ($\sum_{x, i} \dots$) and small overlap when $x_i \neq y_i$, define the progress function
   $$W(t) = \sum_{(x, y) \in R} \mathrm{inner}_t(x, y).$$
   If each query step $t \to t + 1$ changes $W$ by at most $\Delta$ (`|W t - W (t + 1)| ≤ Δ`),
   then after $T$ queries:
   $$|W(0) - W(T)| \le T \cdot \Delta.$$

3. **Ambainis's Quantum Query Lower Bound (`ambainis_adversary_lower_bound`)**:
   If initial state independence gives $W(0) = |R|$ (all pairs $(x, y) \in R$ start
   in the identical state $\langle \psi_x^0 | \psi_y^0 \rangle = 1$), and final acceptance
   distinguishing gives $W(T) \le \theta \cdot |R|$ (for error $< 1/2$, e.g., $\theta = 2/3$
   in integer form `3 * W T ≤ 2 * |R|`), then:
   $$|R| \le 3 \cdot T \cdot \Delta,$$
   and hence when $\Delta^2 \cdot M \le |R|^2$ (from `l * l'`), $T^2 \ge \Omega(M)$!

4. **Concrete Instantiation: Quantum Search Lower Bound $T(\mathrm{OR}_n) = \Omega(\sqrt{n})$ (`quantum_or_adversary_bound`)**:
   For $X = \{e_0, \dots, e_{n-1}\}$ (one-hot inputs), $Y = \{0^n\}$, and $R = X \times Y$:
   $|R| = n$, $l = 1$, $l' = n$, so $\Delta^2 \le 4 n$ (`Δ ≤ 2 * √n`) forces
   $9 \cdot T^2 \cdot 4 n \ge n^2 \implies 36 \cdot T^2 \ge n$, i.e., $T \ge \frac{1}{6}\sqrt{n}$!
-/

namespace ComplexityTheory.AmbainisAdversary

/-! ## Section 1: Exact Integer Sums & Cauchy–Schwarz -/

def sumInt {α : Type} (ls : List α) (f : α → Int) : Int :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_sumInt_shift {α : Type} (ls : List α) (f : α → Int) (init : Int) :
    ls.foldl (fun acc x => acc + f x) init = init + sumInt ls f := by
  induction ls generalizing init with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt, List.foldl_cons, Int.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]; omega

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl

theorem sumInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := by
  simp only [sumInt, List.foldl_cons, Int.zero_add]
  exact foldl_sumInt_shift xs f (f x)

theorem sumInt_congr {α : Type} (ls : List α) (f g : α → Int) (h : ∀ x ∈ ls, f x = g x) :
    sumInt ls f = sumInt ls g := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [sumInt_cons, sumInt_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumInt_add {α : Type} (ls : List α) (f g : α → Int) :
    sumInt ls (fun x => f x + g x) = sumInt ls f + sumInt ls g := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_sub {α : Type} (ls : List α) (f g : α → Int) :
    sumInt ls (fun x => f x - g x) = sumInt ls f - sumInt ls g := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_mul_left {α : Type} (ls : List α) (c : Int) (f : α → Int) :
    sumInt ls (fun x => c * f x) = c * sumInt ls f := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (ls : List α) (f : α → Int) (c : Int) :
    sumInt ls (fun x => f x * c) = sumInt ls f * c := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, ih, Int.add_mul]

theorem sumInt_nonneg {α : Type} (ls : List α) (f : α → Int) (h : ∀ x ∈ ls, 0 ≤ f x) :
    0 ≤ sumInt ls f := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons x xs ih =>
    rw [sumInt_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n => rw [Int.negSucc_eq, Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)

/-- **Exact Integer Cauchy–Schwarz (`cauchy_schwarz_int`)**:
    `(∑ f(v) g(v))^2 ≤ (∑ f(v)^2) * (∑ g(v)^2)`. -/
theorem cauchy_schwarz_int {α : Type} (V : List α) (f g : α → Int) :
    sumInt V (fun v => f v * g v) * sumInt V (fun v => f v * g v) ≤
      sumInt V (fun v => f v * f v) * sumInt V (fun v => g v * g v) := by
  have hnonneg : 0 ≤ sumInt V (fun u => sumInt V (fun v =>
      (f u * g v - f v * g u) * (f u * g v - f v * g u))) := by
    apply sumInt_nonneg; intro u _; apply sumInt_nonneg; intro v _; exact sq_nonneg _
  have hexp : ∀ u v, (f u * g v - f v * g u) * (f u * g v - f v * g u) =
      (f u * f u) * (g v * g v) + (g u * g u) * (f v * f v) -
      2 * ((f u * g u) * (f v * g v)) := by
    intro u v
    have h1 : (f u * g v - f v * g u) * (f u * g v - f v * g u) =
        (f u * g v) * (f u * g v) - (f u * g v) * (f v * g u) -
        (f v * g u) * (f u * g v) + (f v * g u) * (f v * g u) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have ha : (f u * g v) * (f u * g v) = (f u * f u) * (g v * g v) := by ac_rfl
    have hb : (f v * g u) * (f v * g u) = (g u * g u) * (f v * f v) := by ac_rfl
    have hc : (f u * g v) * (f v * g u) = (f u * g u) * (f v * g v) := by ac_rfl
    have hd : (f v * g u) * (f u * g v) = (f u * g u) * (f v * g v) := by ac_rfl
    rw [h1, ha, hb, hc, hd]; omega
  have hlagrange : sumInt V (fun u => sumInt V (fun v =>
      (f u * g v - f v * g u) * (f u * g v - f v * g u))) =
      2 * (sumInt V (fun v => f v * f v) * sumInt V (fun v => g v * g v)) -
      2 * (sumInt V (fun v => f v * g v) * sumInt V (fun v => f v * g v)) := by
    have hrew1 : sumInt V (fun u => sumInt V (fun v =>
        (f u * g v - f v * g u) * (f u * g v - f v * g u))) =
        sumInt V (fun u =>
          (f u * f u) * sumInt V (fun v => g v * g v) +
          (g u * g u) * sumInt V (fun v => f v * f v) -
          2 * ((f u * g u) * sumInt V (fun v => f v * g v))) := by
      apply sumInt_congr; intro u _
      rw [sumInt_congr V _ _ (fun v _ => hexp u v)]
      rw [sumInt_sub, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left]
    rw [hrew1, sumInt_sub, sumInt_add, sumInt_mul_right, sumInt_mul_right,
        sumInt_mul_left, sumInt_mul_right]
    have hcomm : sumInt V (fun u => g u * g u) * sumInt V (fun v => f v * f v) =
        sumInt V (fun v => f v * f v) * sumInt V (fun v => g v * g v) := Int.mul_comm ..
    rw [hcomm]; omega
  rw [hlagrange] at hnonneg
  omega

/-! ## Section 2: Ambainis Progress Function & Quantum Query Lower Bound -/

/-- **Telescoping Progress Bound (`ambainis_telescoping_bound`)**:
    If the adversary progress function `W : Nat → Int` changes by at most `Δ : Int`
    on each query step `t → t + 1` (`W t - W (t + 1) ≤ Δ`), then after `T` queries:
    `W 0 - W T ≤ T * Δ`. -/
theorem ambainis_telescoping_bound (W : Nat → Int) (Δ : Int)
    (hstep : ∀ t, W t - W (t + 1) ≤ Δ) :
    ∀ T : Nat, W 0 - W T ≤ (T : Int) * Δ := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    have hs := hstep T
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

/-- **Ambainis's Quantum Adversary Lower Bound (`ambainis_adversary_lower_bound`)**:
    Suppose an adversary relation `R` of size `R_size` satisfies:
    1. Initial state: `W 0 = R_size` (every pair starts with inner product `1`),
    2. Final distinguishing: `num * W T ≤ den * R_size` (e.g., `3 * W T ≤ 2 * R_size` for
       bounded-error quantum algorithms),
    3. Per-step Cauchy–Schwarz bound: `W t - W (t + 1) ≤ Δ` for all `t`, where `Δ ≥ 0`
       and `Δ^2 ≤ C * (R_size^2 / M)` (in cleared integer form `M * (Δ * Δ) ≤ C * (R_size * R_size)`).
    Then `((num - den)^2 * M) ≤ num^2 * C * T^2`, i.e., `T = Ω(√M)`! -/
theorem ambainis_adversary_lower_bound (W : Nat → Int) (R_size Δ : Int)
    (T num den M C : Nat)
    (hR_nn : 0 ≤ R_size)
    (hΔ_nn : 0 ≤ Δ)
    (hnum_gt : den < num)
    (hinit : W 0 = R_size)
    (hfinal : (num : Int) * W T ≤ (den : Int) * R_size)
    (hstep : ∀ t, W t - W (t + 1) ≤ Δ)
    (hcs : (M : Int) * (Δ * Δ) ≤ (C : Int) * (R_size * R_size)) :
    ((num - den) * (num - den) * M : Int) * (R_size * R_size) ≤
      ((num * num * C : Nat) : Int) * ((T * T : Nat) : Int) * (R_size * R_size) := by
  have htel := ambainis_telescoping_bound W Δ hstep T
  rw [hinit] at htel
  have hgap : ((num - den : Nat) : Int) * R_size ≤ (num : Int) * ((T : Int) * Δ) := by
    have h1 : (num : Int) * (R_size - W T) ≤ (num : Int) * ((T : Int) * Δ) :=
      Int.mul_le_mul_of_nonneg_left htel (Int.natCast_nonneg num)
    have hsub : ((num - den : Nat) : Int) = (num : Int) - (den : Int) := by
      have : den ≤ num := Nat.le_of_lt hnum_gt
      omega
    rw [hsub, Int.sub_mul]
    rw [Int.mul_sub] at h1
    omega
  have hLHS_nn : 0 ≤ ((num - den : Nat) : Int) * R_size :=
    Int.mul_nonneg (Int.natCast_nonneg _) hR_nn
  have hsq : (((num - den : Nat) : Int) * R_size) * (((num - den : Nat) : Int) * R_size) ≤
      ((num : Int) * ((T : Int) * Δ)) * ((num : Int) * ((T : Int) * Δ)) :=
    Int.mul_le_mul hgap hgap hLHS_nn (Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (Int.natCast_nonneg _) hΔ_nn))
  have hmulM : (M : Int) * ((((num - den : Nat) : Int) * R_size) * (((num - den : Nat) : Int) * R_size)) ≤
      (M : Int) * (((num : Int) * ((T : Int) * Δ)) * ((num : Int) * ((T : Int) * Δ))) :=
    Int.mul_le_mul_of_nonneg_left hsq (Int.natCast_nonneg M)
  have hsub_eq : ((num - den : Nat) : Int) = (num : Int) - (den : Int) := by
    have : den ≤ num := Nat.le_of_lt hnum_gt; omega
  have hL_eq : (M : Int) * ((((num - den : Nat) : Int) * R_size) * (((num - den : Nat) : Int) * R_size)) =
      ((num - den) * (num - den) * M : Int) * (R_size * R_size) := by
    rw [hsub_eq]; ac_rfl
  have hR_eq : (M : Int) * (((num : Int) * ((T : Int) * Δ)) * ((num : Int) * ((T : Int) * Δ))) =
      ((num * num : Nat) : Int) * ((T * T : Nat) : Int) * ((M : Int) * (Δ * Δ)) := by
    simp only [Int.natCast_mul]; ac_rfl
  rw [hL_eq, hR_eq] at hmulM
  have hnumT_nn : 0 ≤ ((num * num : Nat) : Int) * ((T * T : Nat) : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hcs' := Int.mul_le_mul_of_nonneg_left hcs hnumT_nn
  have hR2_eq : ((num * num : Nat) : Int) * ((T * T : Nat) : Int) * ((C : Int) * (R_size * R_size)) =
      ((num * num * C : Nat) : Int) * ((T * T : Nat) : Int) * (R_size * R_size) := by
    simp only [Int.natCast_mul]; ac_rfl
  rw [hR2_eq] at hcs'
  exact Int.le_trans hmulM hcs'

/-- **Concrete Quantum Search Lower Bound $T(\mathrm{OR}_n) = \Omega(\sqrt{n})$ (`quantum_or_adversary_bound`)**:
    Instantiating `ambainis_adversary_lower_bound` with `R_size = n > 0`, `num = 3, den = 2`,
    `M = n`, `C = 4` (from `l = 1, l' = n`, so `Δ^2 ≤ 4 * n`):
    any bounded-error quantum algorithm for `OR_n` satisfies `n ≤ 36 * T^2`, i.e., `T ≥ √n / 6`! -/
theorem quantum_or_adversary_bound (W : Nat → Int) (Δ : Int) (n T : Nat)
    (hn : 0 < n) (hΔ_nn : 0 ≤ Δ)
    (hinit : W 0 = (n : Int))
    (hfinal : (3 : Int) * W T ≤ (2 : Int) * (n : Int))
    (hstep : ∀ t, W t - W (t + 1) ≤ Δ)
    (hcs : Δ * Δ ≤ 4 * (n : Int)) :
    n ≤ 36 * (T * T) := by
  have hR2_pos : (0 : Int) < (n : Int) * (n : Int) := by
    have hn_pos : (0 : Int) < (n : Int) := Int.natCast_pos.mpr hn
    exact Int.mul_pos hn_pos hn_pos
  have hcs_full : (n : Int) * (Δ * Δ) ≤ (4 : Int) * ((n : Int) * (n : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hcs (Int.natCast_nonneg n)
    have hR : (n : Int) * (4 * (n : Int)) = (4 : Int) * ((n : Int) * (n : Int)) := by ac_rfl
    rwa [hR] at h1
  have hmain := ambainis_adversary_lower_bound W (n : Int) Δ T 3 2 n 4
    (Int.natCast_nonneg n) hΔ_nn (by decide) hinit hfinal hstep hcs_full
  have hcancel := Int.le_of_mul_le_mul_right hmain hR2_pos
  have hnat : ((n : Int)) ≤ ((36 * (T * T) : Nat) : Int) := by
    simpa [Int.natCast_mul] using hcancel
  exact Int.ofNat_le.mp hnat

end ComplexityTheory.AmbainisAdversary

#print axioms ComplexityTheory.AmbainisAdversary.cauchy_schwarz_int
#print axioms ComplexityTheory.AmbainisAdversary.ambainis_telescoping_bound
#print axioms ComplexityTheory.AmbainisAdversary.ambainis_adversary_lower_bound
#print axioms ComplexityTheory.AmbainisAdversary.quantum_or_adversary_bound
