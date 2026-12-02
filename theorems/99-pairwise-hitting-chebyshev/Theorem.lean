/-!
# Pairwise-Independent Hitting Sets, Chebyshev's Inequality & $\mathbf{RP}$ Amplification

Authors of the original theorems:
  - Benny Chor and Oded Goldreich (1989), "On the power of two-point based sampling",
    Journal of Complexity 5(1), 96–106.
  - Aviad Cohen and Avi Wigderson (1989), "Dispersers, deterministic amplification, and
    weak random sources", FOCS 1989, 14–19.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Standard $\mathbf{RP}$ error reduction from $1/2$ to $1/(2t)$ via $t$ independent
coin flips requires $t \cdot m$ random bits. Using **pairwise-independent** hash
functions $h : [k] \to [M]$, **Chebyshev's inequality** achieves error $\le 1/(2t)$
using only $2m$ random bits ($O(\log M)$ randomness!):

1. **Exact First Moment (`pairwise_first_moment`)**:
   For any $A \subseteq [M]$ and any uniform hash family $H$ of $k$-tuples over $[M]$,
   $\sum_{h \in H} X_A(h) = |H| \cdot k \cdot |A| / M$ (cleared denominators:
   $M \cdot \sum_{h \in H} X_A(h) = |H| \cdot k \cdot |A|$).

2. **Exact Second-Moment / Chebyshev Variance Bound (`pairwise_chebyshev_bound`)**:
   If $H$ is pairwise independent, then
   $$\sum_{h \in H} (M \cdot X_A(h) - k \cdot |A|)^2 = |H| \cdot k \cdot |A| \cdot (M - |A|).$$

3. **Pairwise-Independent $\mathbf{RP}$ Hitting-Set Amplification (`rp_pairwise_amplification`)**:
   If $|A| \ge M / 2$ and $k \ge 1$, then at most $|H| / k$ hashes $h \in H$ miss $A$
   completely ($X_A(h) = 0$)!
-/

namespace ComplexityTheory.PairwiseHittingChebyshev

private def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  (l.map f).sum

private theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl

private theorem sumInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := by
  simp [sumInt]

private theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt_cons, ih]
    omega

private theorem sumInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x - g x) = sumInt l f - sumInt l g := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt_cons, ih]
    omega

private theorem sumInt_const {α : Type} (l : List α) (c : Int) :
    sumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt_cons, ih, List.length_cons, Int.natCast_add, Int.add_mul]
    omega

private theorem sumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumInt l (fun x => c * f x) = c * sumInt l f := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt_cons, ih, Int.mul_add]

private theorem sumInt_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumInt la (fun a => sumInt lb (fun b => f a b)) =
    sumInt lb (fun b => sumInt la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [sumInt_nil]
    symm
    have : sumInt lb (fun _ => (0 : Int)) = 0 := by simp [sumInt_const]
    exact this
  | cons a as ih =>
    simp only [sumInt_cons, ih]
    rw [← sumInt_add]

private theorem sumInt_nonneg {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumInt l f := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt_cons]
    have h1 := hf x (by simp)
    have h2 := ih (fun y hy => hf y (by simp [hy]))
    omega

private theorem sumInt_le_sumInt {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : sumInt l f ≤ sumInt l g := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

/-- A pairwise-independent family `H` of `k`-point samplers over `Fin M`. -/
structure PairwiseFamily (M k : Nat) where
  hashes : List (Fin k → Fin M)
  uniform : ∀ (i : Fin k) (A : Fin M → Bool),
    ((hashes.filter (fun h => A (h i))).length : Int) * (M : Int) =
      (hashes.length : Int) * (((List.finRange M).filter A).length : Int)
  pairwise : ∀ (i j : Fin k), i ≠ j → ∀ (A : Fin M → Bool),
    ((hashes.filter (fun h => A (h i) && A (h j))).length : Int) * ((M : Int) * (M : Int)) =
      (hashes.length : Int) *
        ((((List.finRange M).filter A).length : Int) *
         (((List.finRange M).filter A).length : Int))

def hitCount {M k : Nat} (A : Fin M → Bool) (h : Fin k → Fin M) : Int :=
  sumInt (List.finRange k) (fun i => if A (h i) then 1 else 0)

private theorem sumInt_ind_eq_filter {α : Type} (l : List α) (p : α → Bool) :
    sumInt l (fun x => if p x then (1 : Int) else 0) = ((l.filter p).length : Int) := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt_cons, List.filter_cons]
    cases hp : p x <;> simp [ih]
    omega

/-- **Pairwise First Moment (`pairwise_first_moment`)**:
    `M * ∑_{h ∈ H} X_A(h) = |H| * k * |A|`. -/
theorem pairwise_first_moment {M k : Nat} (F : PairwiseFamily M k) (A : Fin M → Bool) :
    (M : Int) * sumInt F.hashes (hitCount A) =
    (F.hashes.length : Int) * (k : Int) * (((List.finRange M).filter A).length : Int) := by
  unfold hitCount
  rw [sumInt_swap, ← sumInt_mul_left]
  have hterm : ∀ i ∈ List.finRange k,
      (M : Int) * sumInt F.hashes (fun h => if A (h i) then (1 : Int) else 0) =
      (F.hashes.length : Int) * (((List.finRange M).filter A).length : Int) := by
    intro i _
    rw [sumInt_ind_eq_filter, Int.mul_comm]
    exact F.uniform i A
  have hsum : sumInt (List.finRange k)
      (fun i => (M : Int) * sumInt F.hashes (fun h => if A (h i) then (1 : Int) else 0)) =
      sumInt (List.finRange k)
      (fun _ => (F.hashes.length : Int) * (((List.finRange M).filter A).length : Int)) := by
    clear hterm
    induction (List.finRange k) with
    | nil => simp [sumInt]
    | cons i is ih =>
      simp only [sumInt_cons]
      have h1 : (M : Int) * sumInt F.hashes (fun h => if A (h i) then (1 : Int) else 0) =
          (F.hashes.length : Int) * (((List.finRange M).filter A).length : Int) := by
        rw [sumInt_ind_eq_filter, Int.mul_comm]; exact F.uniform i A
      rw [h1, ih]
  have h1 : sumInt (List.finRange k) (fun i => (M : Int) * sumInt F.hashes (fun h => if A (h i) then (1 : Int) else 0)) =
      (M : Int) * sumInt (List.finRange k) (fun i => sumInt F.hashes (fun h => if A (h i) then (1 : Int) else 0)) := by
    rw [sumInt_mul_left]
  rw [h1] at hsum
  rw [← h1] at hsum
  rw [hsum, sumInt_const, List.length_finRange]
  ac_rfl

/-- **Pairwise Second Moment (`pairwise_second_moment`)**:
    `M^2 * ∑_{h ∈ H} X_A(h)^2 = |H| * k * |A| * M + |H| * k * (k - 1) * |A|^2`. -/
theorem pairwise_second_moment {M k : Nat} (F : PairwiseFamily M k) (A : Fin M → Bool) :
    ((M : Int) * (M : Int)) * sumInt F.hashes (fun h => hitCount A h * hitCount A h) =
    (F.hashes.length : Int) * (k : Int) * (((List.finRange M).filter A).length : Int) * (M : Int) +
    (F.hashes.length : Int) * ((k : Int) * ((k : Int) - 1)) *
      ((((List.finRange M).filter A).length : Int) * (((List.finRange M).filter A).length : Int)) := by
  let a : Int := ((List.finRange M).filter A).length
  let H := F.hashes.length
  have hexp : ∀ h : Fin k → Fin M,
      hitCount A h * hitCount A h =
      sumInt (List.finRange k) (fun i =>
        sumInt (List.finRange k) (fun j =>
          if A (h i) && A (h j) then (1 : Int) else 0)) := by
    intro h
    simp only [hitCount]
    have hmul : ∀ (l : List (Fin k)) (g : Fin k → Int),
        sumInt l g * sumInt (List.finRange k) g =
        sumInt l (fun i => sumInt (List.finRange k) (fun j => g i * g j)) := by
      intro l g
      induction l with
      | nil => simp [sumInt]
      | cons i is ih =>
        simp only [sumInt_cons, Int.add_mul, ih, sumInt_mul_left]
    rw [hmul]
    congr 1; funext i; congr 1; funext j
    cases A (h i) <;> cases A (h j) <;> simp
  have hswap : sumInt F.hashes (fun h => hitCount A h * hitCount A h) =
      sumInt (List.finRange k) (fun i =>
        sumInt (List.finRange k) (fun j =>
          sumInt F.hashes (fun h => if A (h i) && A (h j) then (1 : Int) else 0))) := by
    have h1 : sumInt F.hashes (fun h => hitCount A h * hitCount A h) =
        sumInt F.hashes (fun h => sumInt (List.finRange k) (fun i =>
          sumInt (List.finRange k) (fun j => if A (h i) && A (h j) then (1 : Int) else 0))) := by
      congr 1; funext h; exact hexp h
    rw [h1, sumInt_swap]
    congr 1; funext i; rw [sumInt_swap]
  rw [hswap, ← sumInt_mul_left]
  -- Split inner sum into `i = j` and `i ≠ j`
  have hinner : ∀ i : Fin k,
      (M : Int) * (M : Int) *
        sumInt (List.finRange k) (fun j =>
          sumInt F.hashes (fun h => if A (h i) && A (h j) then (1 : Int) else 0)) =
      (H : Int) * a * (M : Int) + (H : Int) * ((k : Int) - 1) * (a * a) := by
    intro i
    rw [← sumInt_mul_left]
    have hsplit : ∀ (l : List (Fin k)), l.Nodup → i ∈ l →
        sumInt l (fun j => (M : Int) * (M : Int) *
          sumInt F.hashes (fun h => if A (h i) && A (h j) then (1 : Int) else 0)) =
        (H : Int) * a * (M : Int) + (H : Int) * ((l.length : Int) - 1) * (a * a) := by
      intro l hnd hmem
      induction l with
      | nil => simp at hmem
      | cons x xs ih =>
        simp only [sumInt_cons]
        rw [List.nodup_cons] at hnd
        rcases List.mem_cons.mp hmem with rfl | hxs
        · have hx_rest : sumInt xs (fun j => (M : Int) * (M : Int) *
              sumInt F.hashes (fun h => if A (h i) && A (h j) then (1 : Int) else 0)) =
              (xs.length : Int) * ((H : Int) * (a * a)) := by
            have hconst : ∀ j ∈ xs, (M : Int) * (M : Int) *
                sumInt F.hashes (fun h => if A (h i) && A (h j) then (1 : Int) else 0) =
                (H : Int) * (a * a) := by
              intro j hj
              have hne : i ≠ j := fun h => hnd.1 (h ▸ hj)
              rw [sumInt_ind_eq_filter, Int.mul_comm]
              exact F.pairwise i j hne A
            clear ih hnd hmem
            induction xs with
            | nil => simp [sumInt]
            | cons y ys ihy =>
              simp only [sumInt_cons]
              rw [hconst y (by simp), ihy (fun z hz => hconst z (by simp [hz]))]
              simp [List.length_cons, Int.natCast_add, Int.add_mul]; omega
          have hdiag : (M : Int) * (M : Int) *
              sumInt F.hashes (fun h => if A (h i) && A (h i) then (1 : Int) else 0) =
              (H : Int) * a * (M : Int) := by
            have heq : (fun h : Fin k → Fin M => if A (h i) && A (h i) then (1 : Int) else 0) =
                (fun h => if A (h i) then (1 : Int) else 0) := by
              funext h; cases A (h i) <;> simp
            rw [heq, sumInt_ind_eq_filter]
            have hu := F.uniform i A
            calc (M : Int) * (M : Int) * ((F.hashes.filter (fun h => A (h i))).length : Int)
                = (M : Int) * (((F.hashes.filter (fun h => A (h i))).length : Int) * (M : Int)) := by ac_rfl
              _ = (M : Int) * ((H : Int) * a) := by rw [hu]
              _ = (H : Int) * a * (M : Int) := by ac_rfl
          rw [hdiag, hx_rest, List.length_cons]
          simp [Int.natCast_add, Int.add_sub_cancel]
          ac_rfl
        · have hne : i ≠ x := fun h => hnd.1 (h ▸ hxs)
          have hpair : (M : Int) * (M : Int) *
              sumInt F.hashes (fun h => if A (h i) && A (h x) then (1 : Int) else 0) =
              (H : Int) * (a * a) := by
            rw [sumInt_ind_eq_filter, Int.mul_comm]
            exact F.pairwise i x hne A
          rw [hpair, ih hnd.2 hxs, List.length_cons]
          simp [Int.natCast_add, Int.mul_sub, Int.sub_mul]
          omega
    have hs := hsplit (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i)
    rwa [List.length_finRange] at hs
  have houter : sumInt (List.finRange k) (fun i => (M : Int) * (M : Int) *
      sumInt (List.finRange k) (fun j =>
        sumInt F.hashes (fun h => if A (h i) && A (h j) then (1 : Int) else 0))) =
      sumInt (List.finRange k) (fun _ => (H : Int) * a * (M : Int) + (H : Int) * ((k : Int) - 1) * (a * a)) := by
    have hconst_sum : ∀ {γ : Type} (l : List γ) (f g : γ → Int), (∀ z, f z = g z) → sumInt l f = sumInt l g := by
      intro γ l f g hfg; congr 1; funext z; exact hfg z
    exact hconst_sum (List.finRange k) _ _ hinner
  rw [houter, sumInt_const, List.length_finRange]
  dsimp only [a, H]
  rw [Int.mul_add]
  congr 1 <;> ac_rfl

/-- **Chebyshev Variance Identity (`pairwise_chebyshev_bound`)**:
    `∑_{h ∈ H} (M * X_A(h) - k * |A|)^2 = |H| * k * |A| * (M - |A|)`. -/
theorem pairwise_chebyshev_bound {M k : Nat} (F : PairwiseFamily M k) (A : Fin M → Bool) :
    sumInt F.hashes (fun h => ((M : Int) * hitCount A h - (k : Int) * (((List.finRange M).filter A).length : Int)) *
        ((M : Int) * hitCount A h - (k : Int) * (((List.finRange M).filter A).length : Int))) =
    (F.hashes.length : Int) * (k : Int) * (((List.finRange M).filter A).length : Int) *
      ((M : Int) - (((List.finRange M).filter A).length : Int)) := by
  let a : Int := ((List.finRange M).filter A).length
  let c : Int := (k : Int) * a
  have hexp : ∀ h : Fin k → Fin M,
      ((M : Int) * hitCount A h - c) * ((M : Int) * hitCount A h - c) =
      ((M : Int) * (M : Int)) * (hitCount A h * hitCount A h) -
        (2 * c) * ((M : Int) * hitCount A h) + c * c := by
    intro h
    have hcm : c * ((M : Int) * hitCount A h) = ((M : Int) * hitCount A h) * c := Int.mul_comm _ _
    have hmm : ((M : Int) * hitCount A h) * ((M : Int) * hitCount A h) = (M : Int) * (M : Int) * (hitCount A h * hitCount A h) := by ac_rfl
    simp [Int.sub_mul, Int.mul_sub]
    rw [hcm, hmm]
    have h2 : (2 * c) * ((M : Int) * hitCount A h) = ((M : Int) * hitCount A h) * c + ((M : Int) * hitCount A h) * c := by
      rw [Int.two_mul, Int.add_mul, Int.mul_comm c _]
    rw [h2]; omega
  have h1 : sumInt F.hashes (fun h => ((M : Int) * hitCount A h - c) * ((M : Int) * hitCount A h - c)) =
      ((M : Int) * (M : Int)) * sumInt F.hashes (fun h => hitCount A h * hitCount A h) -
      (2 * c) * ((M : Int) * sumInt F.hashes (hitCount A)) +
      (F.hashes.length : Int) * (c * c) := by
    have hfun : sumInt F.hashes (fun h => ((M : Int) * hitCount A h - c) * ((M : Int) * hitCount A h - c)) =
        sumInt F.hashes (fun h => ((M : Int) * (M : Int)) * (hitCount A h * hitCount A h) -
          (2 * c) * ((M : Int) * hitCount A h) + c * c) := by
      congr 1; funext h; exact hexp h
    rw [hfun, sumInt_add, sumInt_sub, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left, sumInt_const]
  rw [h1, pairwise_second_moment F A, pairwise_first_moment F A]
  simp only [c, a]
  have ht1 : (2 * ((k : Int) * ((List.filter A (List.finRange M)).length : Int))) *
      ((F.hashes.length : Int) * (k : Int) * ((List.filter A (List.finRange M)).length : Int)) =
      (F.hashes.length : Int) * ((k : Int) * (k : Int)) *
      (((List.filter A (List.finRange M)).length : Int) * ((List.filter A (List.finRange M)).length : Int)) +
      (F.hashes.length : Int) * ((k : Int) * (k : Int)) *
      (((List.filter A (List.finRange M)).length : Int) * ((List.filter A (List.finRange M)).length : Int)) := by
    rw [Int.two_mul, Int.add_mul]; congr 1 <;> ac_rfl
  have ht2 : (F.hashes.length : Int) * (((k : Int) * ((List.filter A (List.finRange M)).length : Int)) *
      ((k : Int) * ((List.filter A (List.finRange M)).length : Int))) =
      (F.hashes.length : Int) * ((k : Int) * (k : Int)) *
      (((List.filter A (List.finRange M)).length : Int) * ((List.filter A (List.finRange M)).length : Int)) := by ac_rfl
  have ht3 : (F.hashes.length : Int) * ((k : Int) * ((k : Int) - 1)) *
      (((List.filter A (List.finRange M)).length : Int) * ((List.filter A (List.finRange M)).length : Int)) =
      (F.hashes.length : Int) * ((k : Int) * (k : Int)) *
      (((List.filter A (List.finRange M)).length : Int) * ((List.filter A (List.finRange M)).length : Int)) -
      (F.hashes.length : Int) * (k : Int) *
      (((List.filter A (List.finRange M)).length : Int) * ((List.filter A (List.finRange M)).length : Int)) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_sub, Int.sub_mul]
  have ht4 : (F.hashes.length : Int) * (k : Int) * ((List.filter A (List.finRange M)).length : Int) *
      ((M : Int) - ((List.filter A (List.finRange M)).length : Int)) =
      (F.hashes.length : Int) * (k : Int) * ((List.filter A (List.finRange M)).length : Int) * (M : Int) -
      (F.hashes.length : Int) * (k : Int) *
      (((List.filter A (List.finRange M)).length : Int) * ((List.filter A (List.finRange M)).length : Int)) := by
    rw [Int.mul_sub]; congr 1; ac_rfl
  rw [ht1, ht2, ht3, ht4]
  omega

/-- **Pairwise-Independent $\mathbf{RP}$ Hitting-Set Amplification (`rp_pairwise_amplification`)**:
    If `|A| ≥ M / 2` (i.e. `M ≤ 2 * |A|`) and `k ≥ 1`, then the number of hashes
    `h ∈ H` that miss `A` completely (`hitCount A h = 0`) is at most `|H| / k`
    (cleared denominators: `missCount * k ≤ |H|`). -/
theorem rp_pairwise_amplification {M k : Nat} (F : PairwiseFamily M k) (A : Fin M → Bool)
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hA : M ≤ 2 * ((List.finRange M).filter A).length) :
    ((F.hashes.filter (fun h => decide (hitCount A h = 0))).length : Int) * (k : Int) ≤
    (F.hashes.length : Int) := by
  let a : Int := ((List.finRange M).filter A).length
  have ha_pos : 1 ≤ a := by omega
  have ha_le : a ≤ M := by
    have := List.length_filter_le A (List.finRange M)
    rw [List.length_finRange] at this
    omega
  have hcheb := pairwise_chebyshev_bound F A
  -- Every `h` with `hitCount A h = 0` contributes `(k * a)^2` to the Chebyshev sum!
  have hterm_ge : ∀ h ∈ F.hashes,
      (if decide (hitCount A h = 0) then (k : Int) * (k : Int) * (a * a) else 0) ≤
      ((M : Int) * hitCount A h - (k : Int) * a) * ((M : Int) * hitCount A h - (k : Int) * a) := by
    intro h _
    split
    · next hz =>
      simp only [decide_eq_true_eq] at hz
      rw [hz, Int.mul_zero, Int.zero_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have : (k : Int) * (k : Int) * (a * a) = (k : Int) * a * ((k : Int) * a) := by ac_rfl
      exact Int.le_of_eq this
    · by_cases hnn : 0 ≤ (M : Int) * hitCount A h - (k : Int) * a
      · exact Int.mul_nonneg hnn hnn
      · have hnp : (M : Int) * hitCount A h - (k : Int) * a ≤ 0 := by omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos hnp hnp
  have hsum_ge := sumInt_le_sumInt F.hashes _ _ hterm_ge
  rw [hcheb] at hsum_ge
  have hmiss : sumInt F.hashes (fun h => if decide (hitCount A h = 0) then (k : Int) * (k : Int) * (a * a) else 0) =
      ((F.hashes.filter (fun h => decide (hitCount A h = 0))).length : Int) * ((k : Int) * (k : Int) * (a * a)) := by
    have hmul : sumInt F.hashes (fun h => if decide (hitCount A h = 0) then (k : Int) * (k : Int) * (a * a) else 0) =
        ((k : Int) * (k : Int) * (a * a)) *
          sumInt F.hashes (fun h => if decide (hitCount A h = 0) then (1 : Int) else 0) := by
      rw [← sumInt_mul_left]
      congr 1; funext h; split <;> simp
    rw [hmul, sumInt_ind_eq_filter, Int.mul_comm]
  rw [hmiss] at hsum_ge
  have hma : a * ((M : Int) - a) ≤ a * a := by
    have : (M : Int) - a ≤ a := by omega
    exact Int.mul_le_mul_of_nonneg_left this (by omega)
  have hbound : ((F.hashes.filter (fun h => decide (hitCount A h = 0))).length : Int) * ((k : Int) * (k : Int) * (a * a)) ≤
      (F.hashes.length : Int) * (k : Int) * (a * a) := by
    have h1 : (F.hashes.length : Int) * (k : Int) * a * ((M : Int) - a) ≤
        (F.hashes.length : Int) * (k : Int) * (a * a) := by
      have hhk : 0 ≤ (F.hashes.length : Int) * (k : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have h2 := Int.mul_le_mul_of_nonneg_left hma hhk
      simpa [Int.mul_assoc] using h2
    exact Int.le_trans hsum_ge h1
  -- Cancel `k * (a * a) > 0`
  have hpos_factor : 0 < (k : Int) * (a * a) := by
    have hk' : (0 : Int) < k := by omega
    have ha2 : 0 < a * a := Int.mul_pos (by omega) (by omega)
    exact Int.mul_pos hk' ha2
  have hcancel : (((F.hashes.filter (fun h => decide (hitCount A h = 0))).length : Int) * (k : Int)) * ((k : Int) * (a * a)) ≤
      (F.hashes.length : Int) * ((k : Int) * (a * a)) := by
    simpa [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hbound
  exact Int.le_of_mul_le_mul_right hcancel hpos_factor

end ComplexityTheory.PairwiseHittingChebyshev

#print axioms ComplexityTheory.PairwiseHittingChebyshev.pairwise_first_moment
#print axioms ComplexityTheory.PairwiseHittingChebyshev.pairwise_second_moment
#print axioms ComplexityTheory.PairwiseHittingChebyshev.pairwise_chebyshev_bound
#print axioms ComplexityTheory.PairwiseHittingChebyshev.rp_pairwise_amplification
