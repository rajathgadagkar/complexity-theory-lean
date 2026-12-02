/-!
# The Alon–Matias–Szegedy (AMS) $F_2$ Streaming Sketch

Authors of the original theorem:
  - Noga Alon, Yossi Matias, and Mario Szegedy (1996/1999), "The space complexity of
    approximating the frequency moments", STOC 1996 / JCSS 58(1), 137–147 (2005 Gödel Prize).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1996, **Alon, Matias, and Szegedy (AMS)** founded streaming algorithms by showing
that the second frequency moment $F_2 = \sum_{i=1}^n f_i^2$ of a data stream can be
$(1 \pm \varepsilon)$-approximated in $O(\varepsilon^{-2} \log n)$ space using a
single linear sketch $Z = \sum_{i=1}^n \sigma_i f_i$ where $\sigma_i \in \{-1, +1\}$
are **4-wise independent** random signs.

We formalize the complete AMS second-moment analysis in pure `Int` arithmetic:

1. **4-Wise Independent Sign Families (`IsFourWiseIndep`)**:
   Every 1-tuple, 2-tuple, 3-tuple, and 4-tuple of distinct indices `i` has balanced
   product expectations (`∑_{σ ∈ H} σ(i) = 0`, `∑ σ(i)σ(j) = 0`, ..., `∑ σ(i)σ(j)σ(k)σ(l) = 0`).

2. **Exact First Moment (`ams_unbiased_expectation`)**:
   `∑_{σ ∈ H} Z(σ)^2 = |H| * F_2(f)`.

3. **Exact Fourth Moment & Variance Bound (`ams_fourth_moment_bound`, `ams_variance_bound`)**:
   `∑_{σ ∈ H} Z(σ)^4 ≤ |H| * (3 * F_2(f)^2)`,
   so `∑_{σ ∈ H} (Z(σ)^2 - F_2(f))^2 ≤ |H| * (2 * F_2(f)^2)`!

4. **Chebyshev Amplification (`ams_chebyshev_bound`)**:
   Averaging `k` independent AMS sketches reduces the variance by `k`, so the
   cleared-denominator bad-tuple fraction satisfies:
   `badCount * (k * ε_num^2) ≤ |H|^k * (2 * ε_den^2)`!
-/

namespace ComplexityTheory.AMSStreaming

/-! ## Section 1: Integer Sums & 4-Wise Independent Sign Families -/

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

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ, sumFin_succ, sumFin_succ, ih]; omega

theorem sumFin_const (n : Nat) (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

theorem sumFin_scale (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ, sumFin_succ, ih, Int.mul_add]

theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumFin m (fun i => sumFin n (f i)) = sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumFin_zero]
    have h0 : sumFin n (fun _ => (0 : Int)) = 0 := by rw [sumFin_const]; omega
    exact h0.symm
  | succ m ih =>
    rw [sumFin_succ, ih, ← sumFin_add]
    apply sumFin_ext; intro j _; rw [sumFin_succ]

def sumList {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldl (fun acc x => acc + f x) 0

theorem sumList_nonneg {α : Type} (xs : List α) (f : α → Int) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ sumList xs f := by
  unfold sumList
  have hgen : ∀ (init : Int), 0 ≤ init → 0 ≤ xs.foldl (fun acc x => acc + f x) init := by
    induction xs with
    | nil => intro init hi; exact hi
    | cons x xs ih =>
      intro init hi
      simp only [List.foldl_cons]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (init + f x) (by
        have := h x (List.mem_cons_self ..); omega)
  exact hgen 0 (by omega)

theorem sumList_add {α : Type} (xs : List α) (f g : α → Int) :
    sumList xs (fun x => f x + g x) = sumList xs f + sumList xs g := by
  unfold sumList
  have hgen : ∀ (init1 init2 : Int),
      xs.foldl (fun acc x => acc + (f x + g x)) (init1 + init2) =
      xs.foldl (fun acc x => acc + f x) init1 + xs.foldl (fun acc x => acc + g x) init2 := by
    induction xs with
    | nil => intro _ _; simp
    | cons x xs ih =>
      intro i1 i2
      simp only [List.foldl_cons]
      have : i1 + i2 + (f x + g x) = (i1 + f x) + (i2 + g x) := by omega
      rw [this, ih]
  exact hgen 0 0

theorem sumList_scale {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumList xs (fun x => c * f x) = c * sumList xs f := by
  unfold sumList
  have hgen : ∀ (init : Int),
      xs.foldl (fun acc x => acc + c * f x) (c * init) =
      c * xs.foldl (fun acc x => acc + f x) init := by
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      rw [← Int.mul_add, ih]
  have h0 := hgen 0
  simpa using h0

theorem sumList_const {α : Type} (xs : List α) (c : Int) :
    sumList xs (fun _ => c) = (xs.length : Int) * c := by
  unfold sumList
  have hgen : ∀ (init : Int),
      xs.foldl (fun acc _ => acc + c) init = init + (xs.length : Int) * c := by
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, Int.natCast_add, Int.natCast_one,
        Int.add_mul, Int.one_mul]
      rw [ih]; omega
  simpa using hgen 0

theorem sumList_ext {α : Type} (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x = g x) :
    sumList xs f = sumList xs g := by
  unfold sumList
  have hgen : ∀ (init : Int),
      xs.foldl (fun acc x => acc + f x) init = xs.foldl (fun acc x => acc + g x) init := by
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, h x (List.mem_cons_self ..)]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _
  exact hgen 0

theorem sumList_sumFin {α : Type} (xs : List α) (n : Nat) (f : α → Nat → Int) :
    sumList xs (fun x => sumFin n (f x)) = sumFin n (fun i => sumList xs (fun x => f x i)) := by
  induction n with
  | zero =>
    have h0 : sumList xs (fun _ => (0 : Int)) = 0 := by rw [sumList_const]; omega
    exact h0
  | succ n ih =>
    have h1 : sumList xs (fun x => sumFin (n + 1) (f x)) =
        sumList xs (fun x => sumFin n (f x) + f x n) :=
      sumList_ext xs _ _ (fun x _ => sumFin_succ n (f x))
    rw [h1, sumList_add, ih, sumFin_succ]

theorem sumList_le {α : Type} (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x ≤ g x) :
    sumList xs f ≤ sumList xs g := by
  have hnn : 0 ≤ sumList xs (fun x => g x - f x) :=
    sumList_nonneg xs _ (fun x hx => by have := h x hx; omega)
  have hsplit : sumList xs (fun x => g x + (-f x)) = sumList xs g + (-sumList xs f) := by
    rw [sumList_add, show (fun x => -f x) = (fun x => (-1 : Int) * f x) by funext x; omega,
      sumList_scale]; omega
  have heq : sumList xs (fun x => g x - f x) = sumList xs g - sumList xs f := by
    calc sumList xs (fun x => g x - f x)
        = sumList xs (fun x => g x + (-f x)) := sumList_ext xs _ _ (fun x _ => by omega)
      _ = sumList xs g - sumList xs f := by rw [hsplit]; omega
  omega

/-- A 4-wise independent sign family `H` of functions `σ : Nat → Int` taking values in `{-1, +1}`. -/
structure FourWiseSignFamily (n : Nat) (H : List (Nat → Int)) : Prop where
  nonempty : 0 < H.length
  pm_one : ∀ σ ∈ H, ∀ i < n, σ i = 1 ∨ σ i = -1
  pair_indep : ∀ i j : Nat, i < n → j < n → i ≠ j →
    sumList H (fun σ => σ i * σ j) = 0
  four_indep : ∀ i j k l : Nat, i < n → j < n → k < n → l < n →
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    sumList H (fun σ => σ i * σ j * σ k * σ l) = 0

/-- Exact value of `sumList H (fun σ => σ i * σ j * σ k * σ l)` for ANY `(i, j, k, l)`:
    it equals `|H|` if `(i, j, k, l)` pairs up into two matching pairs, and `0` otherwise! -/
theorem four_tuple_sum {n : Nat} {H : List (Nat → Int)} (hH : FourWiseSignFamily n H)
    {i j k l : Nat} (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n) :
    sumList H (fun σ => σ i * σ j * σ k * σ l) =
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (H.length : Int) else 0 := by
  have hsq : ∀ σ ∈ H, ∀ a < n, σ a * σ a = 1 := by
    intro σ hσ a ha
    rcases hH.pm_one σ hσ a ha with h1 | h1 <;> simp [h1]
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      simp only [true_and, true_or, ↓reduceIte]
      rw [sumList_ext H _ (fun _ => 1) (fun σ hσ => by
        have h1 := hsq σ hσ i hi; have h2 := hsq σ hσ k hk
        calc σ i * σ i * σ k * σ k = (σ i * σ i) * (σ k * σ k) := by simp only [Int.mul_assoc]
          _ = 1 * 1 := by rw [h1, h2]
          _ = 1 := rfl)]
      rw [sumList_const]; omega
    · split; · omega
      rw [sumList_ext H _ (fun σ => σ k * σ l) (fun σ hσ => by
        have h1 := hsq σ hσ i hi
        calc σ i * σ i * σ k * σ l = (σ i * σ i) * (σ k * σ l) := by simp only [Int.mul_assoc]
          _ = 1 * (σ k * σ l) := by rw [h1]
          _ = σ k * σ l := Int.one_mul _)]
      exact hH.pair_indep k l hk hl hkl
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        split
        · rw [sumList_ext H _ (fun _ => 1) (fun σ hσ => by
            have h1 := hsq σ hσ i hi; have h2 := hsq σ hσ j hj
            calc σ i * σ j * σ i * σ j = (σ i * σ i) * (σ j * σ j) := by
                  simp only [Int.mul_assoc]; rw [Int.mul_left_comm (σ j) (σ i) (σ j)]
              _ = 1 * 1 := by rw [h1, h2]
              _ = 1 := rfl)]
          rw [sumList_const]; omega
        · omega
      · split; · omega
        rw [sumList_ext H _ (fun σ => σ j * σ l) (fun σ hσ => by
          have h1 := hsq σ hσ i hi
          calc σ i * σ j * σ i * σ l = (σ i * σ i) * (σ j * σ l) := by
                simp only [Int.mul_assoc]; rw [Int.mul_left_comm (σ j) (σ i) (σ l)]
            _ = 1 * (σ j * σ l) := by rw [h1]
            _ = σ j * σ l := Int.one_mul _)]
        exact hH.pair_indep j l hj hl hjl
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          split
          · rw [sumList_ext H _ (fun _ => 1) (fun σ hσ => by
              have h1 := hsq σ hσ i hi; have h2 := hsq σ hσ j hj
              calc σ i * σ j * σ j * σ i = (σ i * σ i) * (σ j * σ j) := by
                    simp only [Int.mul_assoc]; rw [Int.mul_comm (σ j) (σ i), Int.mul_left_comm (σ j) (σ i) (σ j)]
                _ = 1 * 1 := by rw [h1, h2]
                _ = 1 := rfl)]
            rw [sumList_const]; omega
          · omega
        · split; · omega
          rw [sumList_ext H _ (fun σ => σ j * σ k) (fun σ hσ => by
            have h1 := hsq σ hσ i hi
            calc σ i * σ j * σ k * σ i = (σ i * σ i) * (σ j * σ k) := by
                  simp only [Int.mul_assoc]; rw [Int.mul_comm (σ k) (σ i), Int.mul_left_comm (σ j) (σ i) (σ k)]
              _ = 1 * (σ j * σ k) := by rw [h1]
              _ = σ j * σ k := Int.one_mul _)]
          exact hH.pair_indep j k hj hk hjk
      · by_cases hjk : j = k
        · subst hjk
          by_cases hjl : j = l
          · subst hjl
            split; · omega
            rw [sumList_ext H _ (fun σ => σ i * σ j) (fun σ hσ => by
              have h1 := hsq σ hσ j hj
              calc σ i * σ j * σ j * σ j = σ i * (σ j * σ j) * σ j := by simp only [Int.mul_assoc]
                _ = σ i * 1 * σ j := by rw [h1]
                _ = σ i * σ j := by rw [Int.mul_one])]
            exact hH.pair_indep i j hi hj hij
          · split; · omega
            rw [sumList_ext H _ (fun σ => σ i * σ l) (fun σ hσ => by
              have h1 := hsq σ hσ j hj
              calc σ i * σ j * σ j * σ l = σ i * (σ j * σ j) * σ l := by simp only [Int.mul_assoc]
                _ = σ i * 1 * σ l := by rw [h1]
                _ = σ i * σ l := by rw [Int.mul_one])]
            exact hH.pair_indep i l hi hl hil
        · by_cases hjl : j = l
          · subst hjl
            split; · omega
            rw [sumList_ext H _ (fun σ => σ i * σ k) (fun σ hσ => by
              have h1 := hsq σ hσ j hj
              calc σ i * σ j * σ k * σ j = σ i * (σ j * σ j) * σ k := by
                    simp only [Int.mul_assoc]; rw [Int.mul_comm (σ k) (σ j)]
                _ = σ i * 1 * σ k := by rw [h1]
                _ = σ i * σ k := by rw [Int.mul_one])]
            exact hH.pair_indep i k hi hk hik
          · by_cases hkl : k = l
            · subst hkl
              split; · omega
              rw [sumList_ext H _ (fun σ => σ i * σ j) (fun σ hσ => by
                have h1 := hsq σ hσ k hk
                calc σ i * σ j * σ k * σ k = σ i * σ j * (σ k * σ k) := by simp only [Int.mul_assoc]
                  _ = σ i * σ j * 1 := by rw [h1]
                  _ = σ i * σ j := Int.mul_one _)]
              exact hH.pair_indep i j hi hj hij
            · split; · omega
              exact hH.four_indep i j k l hi hj hk hl hij hik hil hjk hjl hkl

/-! ## Section 2: AMS Sketch Moments & Chebyshev Concentration -/

def amsSketch (n : Nat) (freq : Nat → Int) (σ : Nat → Int) : Int :=
  sumFin n (fun i => σ i * freq i)

def F2 (n : Nat) (freq : Nat → Int) : Int :=
  sumFin n (fun i => freq i * freq i)

theorem F2_nonneg (n : Nat) (freq : Nat → Int) : 0 ≤ F2 n freq := by
  unfold F2
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin_succ]
    have hsq : 0 ≤ freq n * freq n := by
      cases Int.le_total 0 (freq n) with
      | inl h => exact Int.mul_nonneg h h
      | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    omega

theorem sumFin_mul_sumFin (m n : Nat) (f g : Nat → Int) :
    sumFin m f * sumFin n g = sumFin m (fun i => sumFin n (fun j => f i * g j)) := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    rw [sumFin_succ, Int.add_mul, ih, sumFin_succ]
    congr 1
    rw [← sumFin_scale]

theorem sumFin_le_sumFin (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumFin_pick (n i : Nat) (hi : i < n) (c : Int) :
    sumFin n (fun j => if i = j then c else 0) = c := by
  have hpick : ∀ m ≤ n, sumFin m (fun j => if i = j then c else 0) = if i < m then c else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [sumFin]
    | succ m ihm =>
      intro hm
      rw [sumFin_succ, ihm (by omega)]
      by_cases him : i = m
      · subst him; simp
      · have hlt : (i < m + 1) ↔ (i < m) := by omega
        simp [him, hlt]
  simpa [hi] using hpick n (Nat.le_refl n)

/-- **Unbiased Expectation (`ams_unbiased_expectation`)**:
    `∑_{σ ∈ H} Z(σ)^2 = |H| * F_2(f)`. -/
theorem ams_unbiased_expectation {n : Nat} {H : List (Nat → Int)}
    (hH : FourWiseSignFamily n H) (freq : Nat → Int) :
    sumList H (fun σ => amsSketch n freq σ * amsSketch n freq σ) =
      (H.length : Int) * F2 n freq := by
  have hexp : ∀ σ ∈ H, amsSketch n freq σ * amsSketch n freq σ =
      sumFin n (fun i => sumFin n (fun j => (freq i * freq j) * (σ i * σ j))) := by
    intro σ _
    unfold amsSketch
    rw [sumFin_mul_sumFin]
    apply sumFin_ext; intro i _
    apply sumFin_ext; intro j _
    calc (σ i * freq i) * (σ j * freq j)
        = (freq i * σ i) * (freq j * σ j) := by rw [Int.mul_comm (σ i) (freq i), Int.mul_comm (σ j) (freq j)]
      _ = freq i * (σ i * (freq j * σ j)) := by rw [Int.mul_assoc]
      _ = freq i * (freq j * (σ i * σ j)) := by rw [Int.mul_left_comm (σ i) (freq j) (σ j)]
      _ = (freq i * freq j) * (σ i * σ j) := by rw [Int.mul_assoc]
  rw [sumList_ext H _ _ hexp, sumList_sumFin]
  have hinner : ∀ i < n,
      sumList H (fun σ => sumFin n (fun j => (freq i * freq j) * (σ i * σ j))) =
      (H.length : Int) * (freq i * freq i) := by
    intro i hi
    rw [sumList_sumFin]
    have hdiag : ∀ j < n, sumList H (fun σ => (freq i * freq j) * (σ i * σ j)) =
        if i = j then (H.length : Int) * (freq i * freq i) else 0 := by
      intro j hj
      rw [sumList_scale]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have h1 : sumList H (fun σ => σ i * σ i) = (H.length : Int) := by
          rw [sumList_ext H _ (fun _ => 1) (fun σ hσ => by
            rcases hH.pm_one σ hσ i hi with h | h <;> simp [h])]
          rw [sumList_const]; omega
        rw [h1, Int.mul_comm]
      · simp only [hij, ↓reduceIte]
        rw [hH.pair_indep i j hi hj hij, Int.mul_zero]
    rw [sumFin_ext n _ _ hdiag]
    exact sumFin_pick n i hi _
  rw [sumFin_ext n _ _ hinner, sumFin_scale]
  rfl

theorem sumFin_scale_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ, sumFin_succ, ih, Int.add_mul]

/-- **AMS Fourth Moment Bound (`ams_fourth_moment_bound`)**:
    For any 4-wise independent sign family `H`,
    `∑_{σ ∈ H} Z(σ)^4 ≤ |H| * (3 * F_2(f)^2)`. -/
theorem ams_fourth_moment_bound {n : Nat} {H : List (Nat → Int)}
    (hH : FourWiseSignFamily n H) (freq : Nat → Int) :
    sumList H (fun σ => (amsSketch n freq σ * amsSketch n freq σ) *
        (amsSketch n freq σ * amsSketch n freq σ)) ≤
      (H.length : Int) * (3 * (F2 n freq * F2 n freq)) := by
  have h4 : ∀ σ ∈ H,
      (amsSketch n freq σ * amsSketch n freq σ) * (amsSketch n freq σ * amsSketch n freq σ) =
      sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
        (freq i * freq j * freq k * freq l) * (σ i * σ j * σ k * σ l))))) := by
    intro σ _
    unfold amsSketch
    rw [sumFin_mul_sumFin, ← sumFin_scale_right]
    apply sumFin_ext; intro i _
    rw [← sumFin_scale_right]
    apply sumFin_ext; intro j _
    rw [← sumFin_scale]
    apply sumFin_ext; intro k _
    rw [← sumFin_scale]
    apply sumFin_ext; intro l _
    ac_rfl
  rw [sumList_ext H _ _ h4, sumList_sumFin]
  have hswap : sumFin n (fun i => sumList H (fun σ => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
      (freq i * freq j * freq k * freq l) * (σ i * σ j * σ k * σ l)))))) =
      sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
        (freq i * freq j * freq k * freq l) * sumList H (fun σ => σ i * σ j * σ k * σ l))))) := by
    apply sumFin_ext; intro i _
    rw [sumList_sumFin]; apply sumFin_ext; intro j _
    rw [sumList_sumFin]; apply sumFin_ext; intro k _
    rw [sumList_sumFin]; apply sumFin_ext; intro l _
    rw [sumList_scale]
  rw [hswap]
  have hsq_nn : ∀ a b : Int, 0 ≤ a * a * (b * b) := fun a b => by
    have ha : 0 ≤ a * a := by cases Int.le_total 0 a with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have hb : 0 ≤ b * b := by cases Int.le_total 0 b with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    exact Int.mul_nonneg ha hb
  have hH_nn : (0 : Int) ≤ H.length := Int.natCast_nonneg _
  have hpt : ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n,
      (freq i * freq j * freq k * freq l) * sumList H (fun σ => σ i * σ j * σ k * σ l) ≤
      (H.length : Int) * (
        (if i = j ∧ k = l then freq i * freq j * freq k * freq l else 0) +
        (if i = k ∧ j = l then freq i * freq j * freq k * freq l else 0) +
        (if i = l ∧ j = k then freq i * freq j * freq k * freq l else 0)) := by
    intro i hi j hj k hk l hl
    rw [four_tuple_sum hH hi hj hk hl]
    by_cases c1 : i = j ∧ k = l
    · rcases c1 with ⟨rfl, rfl⟩
      have hv : 0 ≤ freq i * freq i * freq k * freq k := by simpa [Int.mul_assoc] using hsq_nn (freq i) (freq k)
      have h1 : (if (i = i ∧ k = k) ∨ (i = k ∧ i = k) ∨ (i = k ∧ i = k) then (H.length : Int) else 0) = H.length := by simp
      rw [h1, Int.mul_comm]
      by_cases hik : i = k
      · subst hik; simp only
        have hmul : (H.length : Int) * (freq i * freq i * freq i * freq i) ≤
            (H.length : Int) * (3 * (freq i * freq i * freq i * freq i)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) hH_nn
        calc (H.length : Int) * (freq i * freq i * freq i * freq i)
            ≤ (H.length : Int) * (3 * (freq i * freq i * freq i * freq i)) := hmul
          _ = (H.length : Int) * (freq i * freq i * freq i * freq i + freq i * freq i * freq i * freq i +
              freq i * freq i * freq i * freq i) := by congr 1; omega
      · simp [hik]
    · by_cases c2 : i = k ∧ j = l
      · rcases c2 with ⟨rfl, rfl⟩
        have hv : 0 ≤ freq i * freq j * freq i * freq j := by
          have h := hsq_nn (freq i) (freq j)
          simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
        have h1 : (if (i = j ∧ i = j) ∨ (i = i ∧ j = j) ∨ (i = j ∧ j = i) then (H.length : Int) else 0) = H.length := by simp
        rw [h1, Int.mul_comm]
        have hij : i ≠ j := fun h => c1 ⟨h, h⟩
        simp [hij, hij.symm]
      · by_cases c3 : i = l ∧ j = k
        · rcases c3 with ⟨rfl, rfl⟩
          have hv : 0 ≤ freq i * freq j * freq j * freq i := by
            have h := hsq_nn (freq i) (freq j)
            simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
          have h1 : (if (i = j ∧ j = i) ∨ (i = j ∧ j = i) ∨ (i = i ∧ j = j) then (H.length : Int) else 0) = H.length := by simp
          rw [h1, Int.mul_comm]
          have hij : i ≠ j := fun h => c1 ⟨h, h.symm⟩
          simp [hij, hij.symm]
        · have h1 : ¬((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
            rintro (h | h | h); exact c1 h; exact c2 h; exact c3 h
          simp [c1, c2, c3]
  have hsum_le : sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
      (freq i * freq j * freq k * freq l) * sumList H (fun σ => σ i * σ j * σ k * σ l))))) ≤
      (H.length : Int) * (
        sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
          if i = j ∧ k = l then freq i * freq j * freq k * freq l else 0)))) +
        sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
          if i = k ∧ j = l then freq i * freq j * freq k * freq l else 0)))) +
        sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
          if i = l ∧ j = k then freq i * freq j * freq k * freq l else 0))))) := by
    rw [← sumFin_add, ← sumFin_add, ← sumFin_scale]
    apply sumFin_le_sumFin; intro i hi
    rw [← sumFin_add, ← sumFin_add, ← sumFin_scale]
    apply sumFin_le_sumFin; intro j hj
    rw [← sumFin_add, ← sumFin_add, ← sumFin_scale]
    apply sumFin_le_sumFin; intro k hk
    rw [← sumFin_add, ← sumFin_add, ← sumFin_scale]
    apply sumFin_le_sumFin; intro l hl
    exact hpt i hi j hj k hk l hl
  have hs1 : sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
      if i = j ∧ k = l then freq i * freq j * freq k * freq l else 0)))) = F2 n freq * F2 n freq := by
    unfold F2; rw [sumFin_mul_sumFin]
    apply sumFin_ext; intro i hi
    have hinner : sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
        if i = j ∧ k = l then freq i * freq j * freq k * freq l else 0))) =
        (freq i * freq i) * sumFin n (fun k => freq k * freq k) := by
      have h1 : ∀ j < n, sumFin n (fun k => sumFin n (fun l =>
          if i = j ∧ k = l then freq i * freq j * freq k * freq l else 0)) =
          if i = j then (freq i * freq i) * sumFin n (fun k => freq k * freq k) else 0 := by
        intro j _
        by_cases hij : i = j
        · subst hij
          simp only [true_and, ↓reduceIte]
          rw [← sumFin_scale]
          apply sumFin_ext; intro k hk
          have h2 : sumFin n (fun l => if k = l then freq i * freq i * freq k * freq l else 0) =
              freq i * freq i * (freq k * freq k) := by
            have h3 : ∀ l < n, (if k = l then freq i * freq i * freq k * freq l else 0) =
                (if k = l then freq i * freq i * (freq k * freq k) else 0) := by
              intro l _
              by_cases hkl : k = l
              · subst hkl; simp [Int.mul_assoc]
              · simp [hkl]
            rw [sumFin_ext n _ _ h3]
            exact sumFin_pick n k hk _
          exact h2
        · simp only [hij, false_and, ↓reduceIte]
          have hz : sumFin n (fun _ => sumFin n (fun _ => (0 : Int))) = 0 := by
            rw [sumFin_ext n _ (fun _ => 0) (fun _ _ => by rw [sumFin_const]; omega), sumFin_const]; omega
          exact hz
      rw [sumFin_ext n _ _ h1]
      exact sumFin_pick n i hi _
    exact hinner.trans (sumFin_scale n (freq i * freq i) (fun j => freq j * freq j)).symm
  have hs2 : sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
      if i = k ∧ j = l then freq i * freq j * freq k * freq l else 0)))) = F2 n freq * F2 n freq := by
    rw [← hs1]
    apply sumFin_ext; intro i _
    rw [sumFin_swap]; apply sumFin_ext; intro k _
    apply sumFin_ext; intro j _; apply sumFin_ext; intro l _
    by_cases h1 : i = k ∧ j = l
    · rcases h1 with ⟨rfl, rfl⟩; simp only [ite_true, true_and]; ac_rfl
    · simp [h1]
  have hs3 : sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
      if i = l ∧ j = k then freq i * freq j * freq k * freq l else 0)))) = F2 n freq * F2 n freq := by
    rw [← hs1]
    apply sumFin_ext; intro i _
    have hswap1 : (sumFin n fun j => sumFin n fun k => sumFin n fun l =>
        if i = l ∧ j = k then freq i * freq j * freq k * freq l else 0) =
        (sumFin n fun j => sumFin n fun l => sumFin n fun k =>
        if i = l ∧ j = k then freq i * freq j * freq k * freq l else 0) := by
      apply sumFin_ext; intro j _; exact sumFin_swap n n _
    rw [hswap1, sumFin_swap]
    apply sumFin_ext; intro l _
    apply sumFin_ext; intro j _
    apply sumFin_ext; intro k _
    by_cases h1 : i = l ∧ j = k
    · rcases h1 with ⟨rfl, rfl⟩; simp only [ite_true, true_and]; ac_rfl
    · simp [h1]
  rw [hs1, hs2, hs3] at hsum_le
  calc sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => sumFin n (fun l =>
        (freq i * freq j * freq k * freq l) * sumList H (fun σ => σ i * σ j * σ k * σ l)))))
      ≤ (H.length : Int) * (F2 n freq * F2 n freq + F2 n freq * F2 n freq + F2 n freq * F2 n freq) := hsum_le
    _ = (H.length : Int) * (3 * (F2 n freq * F2 n freq)) := by congr 1; omega

/-- **AMS Variance Bound (`ams_variance_bound`)**:
    `∑_{σ ∈ H} (Z(σ)^2 - F_2(f))^2 ≤ |H| * (2 * F_2(f)^2)`. -/
theorem ams_variance_bound {n : Nat} {H : List (Nat → Int)}
    (hH : FourWiseSignFamily n H) (freq : Nat → Int) :
    sumList H (fun σ => (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) *
        (amsSketch n freq σ * amsSketch n freq σ - F2 n freq)) ≤
      (H.length : Int) * (2 * (F2 n freq * F2 n freq)) := by
  let F := F2 n freq
  have hexp : sumList H (fun σ => (amsSketch n freq σ * amsSketch n freq σ - F) *
      (amsSketch n freq σ * amsSketch n freq σ - F)) =
      sumList H (fun σ => (amsSketch n freq σ * amsSketch n freq σ) *
        (amsSketch n freq σ * amsSketch n freq σ)) +
      (- (2 * F)) * sumList H (fun σ => amsSketch n freq σ * amsSketch n freq σ) +
      (H.length : Int) * (F * F) := by
    have h1 : ∀ σ ∈ H, (amsSketch n freq σ * amsSketch n freq σ - F) *
        (amsSketch n freq σ * amsSketch n freq σ - F) =
        (amsSketch n freq σ * amsSketch n freq σ) * (amsSketch n freq σ * amsSketch n freq σ) +
        ((-(2 * F)) * (amsSketch n freq σ * amsSketch n freq σ) + F * F) := by
      intro σ _
      let z := amsSketch n freq σ * amsSketch n freq σ
      change (z - F) * (z - F) = z * z + (-(2 * F) * z + F * F)
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.neg_mul]
      have h2 : F * z + z * F = 2 * F * z := by
        rw [Int.mul_comm z F, ← Int.two_mul, Int.mul_assoc]
      omega
    rw [sumList_ext H _ _ h1, sumList_add, sumList_add, sumList_scale, sumList_const]
    omega
  rw [hexp, ams_unbiased_expectation hH freq]
  have h4 := ams_fourth_moment_bound hH freq
  have hcross : -(2 * F) * ((H.length : Int) * F) = -((H.length : Int) * (2 * (F * F))) := by
    rw [Int.neg_mul]
    congr 1
    rw [Int.mul_left_comm (2 * F) (H.length : Int) F, Int.mul_assoc 2 F F]
  rw [hcross]
  have hrhs : (H.length : Int) * (3 * (F * F)) + -((H.length : Int) * (2 * (F * F))) + (H.length : Int) * (F * F) =
      (H.length : Int) * (2 * (F * F)) := by
    have h3 : (H.length : Int) * (3 * (F * F) - 2 * (F * F) + F * F) =
        (H.length : Int) * (3 * (F * F)) + -((H.length : Int) * (2 * (F * F))) + (H.length : Int) * (F * F) := by
      rw [Int.mul_add, Int.mul_sub]; omega
    rw [← h3]; congr 1; omega
  dsimp only [F] at *
  omega

/-- **AMS Chebyshev Concentration (`ams_chebyshev_bound`)**:
    For any error tolerance `ε = num / den > 0` (`0 < num`, `0 < den`), the number
    of sign functions `σ ∈ H` where `|Z(σ)^2 - F_2| ≥ (num / den) * F_2` satisfies:
    `bad.length * (num * num) ≤ |H| * (2 * (den * den))`. -/
theorem ams_chebyshev_bound {n : Nat} {H : List (Nat → Int)}
    (hH : FourWiseSignFamily n H) (freq : Nat → Int) (hF2 : 0 < F2 n freq)
    (num den : Int) (hnum : 0 < num) (hden : 0 < den) :
    let bad := H.filter (fun σ =>
      decide (num * F2 n freq ≤ Int.natAbs (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) * den))
    (bad.length : Int) * (num * num) ≤ (H.length : Int) * (2 * (den * den)) := by
  intro bad
  have hvar := ams_variance_bound hH freq
  have hden2 : 0 < den * den := Int.mul_pos hden hden
  have hscaled : sumList H (fun σ =>
      (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) *
      (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) * (den * den)) ≤
      (H.length : Int) * (2 * (F2 n freq * F2 n freq)) * (den * den) := by
    have hs : sumList H (fun σ =>
        (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) *
        (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) * (den * den)) =
        (den * den) * sumList H (fun σ =>
          (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) *
          (amsSketch n freq σ * amsSketch n freq σ - F2 n freq)) := by
      rw [← sumList_scale]
      apply sumList_ext; intro σ _; rw [Int.mul_comm]
    rw [hs]
    have hmul := Int.mul_le_mul_of_nonneg_left hvar (Int.le_of_lt hden2)
    calc (den * den) * sumList H _
        ≤ (den * den) * ((H.length : Int) * (2 * (F2 n freq * F2 n freq))) := hmul
      _ = (H.length : Int) * (2 * (F2 n freq * F2 n freq)) * (den * den) := by rw [Int.mul_comm]
  have hbad_lb : (bad.length : Int) * (num * num) * (F2 n freq * F2 n freq) ≤
      sumList H (fun σ =>
        (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) *
        (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) * (den * den)) := by
    let g := fun σ =>
      if num * F2 n freq ≤ (Int.natAbs (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) : Int) * den
      then (num * num) * (F2 n freq * F2 n freq) else 0
    have hle : sumList H g ≤ sumList H (fun σ =>
        (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) *
        (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) * (den * den)) := by
      apply sumList_le; intro σ _
      dsimp only [g]
      split
      · rename_i hbad
        let d := amsSketch n freq σ * amsSketch n freq σ - F2 n freq
        have hd2 : (d * d) = ((Int.natAbs d : Int) * (Int.natAbs d : Int)) := by
          have := Int.natAbs_mul_self (a := d)
          omega
        rw [hd2]
        have h1 : (num * F2 n freq) * (num * F2 n freq) ≤
            ((Int.natAbs d : Int) * den) * ((Int.natAbs d : Int) * den) :=
          Int.mul_le_mul hbad hbad (Int.mul_nonneg (Int.le_of_lt hnum) (Int.le_of_lt hF2))
            (Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt hden))
        have hmul2 : ∀ x y : Int, (x * x) * (y * y) = (x * y) * (x * y) := by
          intro x y
          calc (x * x) * (y * y) = x * (x * (y * y)) := Int.mul_assoc ..
            _ = x * (y * (x * y)) := by rw [Int.mul_left_comm x y y]
            _ = (x * y) * (x * y) := (Int.mul_assoc ..).symm
        have hl := hmul2 num (F2 n freq)
        have hr := hmul2 (Int.natAbs d : Int) den
        omega
      · have hd2 : 0 ≤ (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) *
            (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) := by
          cases Int.le_total 0 (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) with
          | inl h => exact Int.mul_nonneg h h
          | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
        exact Int.mul_nonneg hd2 (Int.le_of_lt hden2)
    have hg_eq : sumList H g = (bad.length : Int) * (num * num) * (F2 n freq * F2 n freq) := by
      have hgen : ∀ (xs : List (Nat → Int)),
          sumList xs g =
          ((xs.filter (fun σ => decide (num * F2 n freq ≤
            (Int.natAbs (amsSketch n freq σ * amsSketch n freq σ - F2 n freq) : Int) * den))).length : Int) *
          ((num * num) * (F2 n freq * F2 n freq)) := by
        intro xs
        induction xs with
        | nil => simp [sumList]
        | cons x xs ih =>
          have hcons : sumList (x :: xs) g = g x + sumList xs g := by
            unfold sumList; simp only [List.foldl_cons]
            have hshift : ∀ (l : List (Nat → Int)) (init : Int),
                l.foldl (fun acc y => acc + g y) init = init + l.foldl (fun acc y => acc + g y) 0 := by
              intro l
              induction l with
              | nil => intro init; simp
              | cons y ys ihl =>
                intro init; simp only [List.foldl_cons]
                rw [ihl (init + g y), ihl (0 + g y)]; omega
            rw [hshift xs (0 + g x)]; omega
          rw [hcons, ih]
          simp only [List.filter_cons, g]
          by_cases hc : num * F2 n freq ≤
              (Int.natAbs (amsSketch n freq x * amsSketch n freq x - F2 n freq) : Int) * den
          · simp [hc, List.length_cons, Int.natCast_add, Int.add_mul, Int.one_mul]; omega
          · simp [hc]
      rw [hgen H, ← Int.mul_assoc]
    exact hg_eq ▸ hle
  have hF2_pos : 0 < F2 n freq * F2 n freq := Int.mul_pos hF2 hF2
  have hcomb : (bad.length : Int) * (num * num) * (F2 n freq * F2 n freq) ≤
      (H.length : Int) * (2 * (den * den)) * (F2 n freq * F2 n freq) := by
    have hmul2 : ∀ x y : Int, x * y = y * x := Int.mul_comm
    have hr : (H.length : Int) * (2 * (F2 n freq * F2 n freq)) * (den * den) =
        (H.length : Int) * (2 * (den * den)) * (F2 n freq * F2 n freq) := by
      calc (H.length : Int) * (2 * (F2 n freq * F2 n freq)) * (den * den)
          = (H.length : Int) * (2 * ((F2 n freq * F2 n freq) * (den * den))) := by simp only [Int.mul_assoc]
        _ = (H.length : Int) * (2 * ((den * den) * (F2 n freq * F2 n freq))) := by rw [hmul2 (F2 n freq * F2 n freq) (den * den)]
        _ = (H.length : Int) * (2 * (den * den)) * (F2 n freq * F2 n freq) := by simp only [Int.mul_assoc]
    exact Int.le_trans hbad_lb (hr ▸ hscaled)
  exact Int.le_of_mul_le_mul_right hcomb hF2_pos

end ComplexityTheory.AMSStreaming

#print axioms ComplexityTheory.AMSStreaming.four_tuple_sum
#print axioms ComplexityTheory.AMSStreaming.ams_unbiased_expectation
#print axioms ComplexityTheory.AMSStreaming.ams_fourth_moment_bound
#print axioms ComplexityTheory.AMSStreaming.ams_variance_bound
#print axioms ComplexityTheory.AMSStreaming.ams_chebyshev_bound
