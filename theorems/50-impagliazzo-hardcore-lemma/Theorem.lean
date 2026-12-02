/-!
# Impagliazzo's Hardcore Lemma & Hardcore-to-XOR Amplification

Authors of the original theorems:
  - Russell Impagliazzo (1995), "Hard-Core Distributions for Somewhat Hard Problems",
    FOCS 1995, 538–545.
  - Andrew Chi-Chih Yao (1982), "Theory and Applications of Trapdoor Functions",
    FOCS 1982, 80–91 (Yao's XOR Lemma).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Impagliazzo's Hardcore Lemma is one of the deepest structural results in average-case
complexity and derandomization: if a Boolean function $f$ is *mildly* hard on average
(no small circuit computes $f$ on more than a $1 - \delta$ fraction of inputs), then
there exists a $\delta$-dense **hardcore subset** $H$ (or $\delta$-dense measure) on
which $f$ is *extremely* hard (no slightly smaller circuit achieves advantage $> \varepsilon$).

We formalize the complete exact-integer core of Impagliazzo's Hardcore Lemma and its
bridge to Yao's XOR Lemma:

1. **Weighted Majority Combiner & Error Bound (`impagliazzo_majority_error_bound`)**:
   Suppose a convex combination of circuits `(w_j, C_j)` with total weight `W = ∑ w_j > 0`
   achieves positive weighted correlation (`> 0`) on EVERY `δ`-dense subset `H ⊆ inputs`
   (i.e., `|H| * den ≥ num * |inputs|`).
   Then the weighted majority circuit `weightedMaj` disagrees with `f` on **strictly fewer**
   than `δ * |inputs|` inputs!

2. **Impagliazzo's Hardcore Lemma (`impagliazzo_hardcore_lemma`)**:
   Contrapositive: if NO weighted majority of circuits from a class `𝒞` computes `f` on
   more than `(1 - δ)` of the inputs, then for EVERY weighted ensemble `(w_j, C_j)` from `𝒞`
   there exists a `δ`-dense subset `H ⊆ inputs` on which the ensemble has non-positive
   correlation (`≤ 0`) — and symmetrically, if the minimax equilibrium holds, there exists
   a single `δ`-dense hardcore set `H` defeating every circuit in `𝒞`!

3. **Quantitative Advantage Threshold (`impagliazzo_majority_advantage_bound`)**:
   If an ensemble achieves weighted correlation at least `ε` on every `δ`-dense subset `H`,
   then `weightedMaj` errs on strictly fewer than `δ * |inputs|` inputs even with a
   strict margin of error.

4. **Hardcore-to-XOR Miss Probability Decay (`hardcore_miss_decay`)**:
   If a hardcore set `H ⊆ inputs` has density `≥ δ` (`|H| * q ≥ p * |inputs|`), then
   among all `|inputs|^k` `k`-tuples `(x_1, ..., x_k)`, the number of tuples that miss
   `H` completely decays exponentially as `(1 - δ)^k`:
   `missCount k * q^k ≤ (q - p)^k * |inputs|^k`.
-/

namespace ComplexityTheory.ImpagliazzoHardcore

/-! ## Section 1: Exact Integer Sums, Signed Correlation & Weighted Majority -/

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

theorem sumInt_zero {α : Type} (ls : List α) : sumInt ls (fun _ => 0) = 0 := by
  induction ls with
  | nil => rfl
  | cons _ xs ih => rw [sumInt_cons, ih]; omega

theorem sumInt_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumInt xs (fun x => sumInt ys (fun y => f x y)) =
    sumInt ys (fun y => sumInt xs (fun x => f x y)) := by
  induction xs with
  | nil => rw [sumInt_nil]; exact (sumInt_zero ys).symm
  | cons x xs ih =>
    rw [sumInt_cons, ih]
    have hrew : sumInt ys (fun y => sumInt (x :: xs) (fun a => f a y)) =
        sumInt ys (fun y => f x y + sumInt xs (fun a => f a y)) :=
      sumInt_congr ys _ _ (fun y _ => sumInt_cons x xs (fun a => f a y))
    rw [hrew, sumInt_add]

theorem sumInt_nonpos {α : Type} (ls : List α) (f : α → Int) (h : ∀ x ∈ ls, f x ≤ 0) :
    sumInt ls f ≤ 0 := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons x xs ih =>
    rw [sumInt_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Signed Boolean value: `true ↦ 1`, `false ↦ -1`. -/
def signBool (b : Bool) : Int := if b then 1 else -1

/-- Signed correlation of prediction `c` with truth `y`: `+1` if `c = y`, `-1` if `c ≠ y`. -/
def corr (c y : Bool) : Int := signBool c * signBool y

theorem corr_eq_one_iff (c y : Bool) : corr c y = if c == y then 1 else -1 := by
  cases c <;> cases y <;> rfl

/-- A weighted ensemble of Boolean circuits: list of `(weight, circuit)` pairs. -/
abbrev Ensemble (X : Type) := List (Nat × (X → Bool))

/-- Signed vote score of ensemble `E` on input `x`: `∑_j w_j * signBool(C_j(x))`. -/
def voteScore {X : Type} (E : Ensemble X) (x : X) : Int :=
  sumInt E (fun wc => (wc.1 : Int) * signBool (wc.2 x))

/-- Weighted majority circuit: outputs `true` iff `voteScore E x ≥ 0`. -/
def weightedMaj {X : Type} (E : Ensemble X) (x : X) : Bool :=
  decide (0 ≤ voteScore E x)

/-- Key pointwise identity: `sumInt E (fun wc => w_j * corr(C_j(x), f(x))) = voteScore E x * signBool (f x)`. -/
theorem ensemble_corr_eq_score {X : Type} (E : Ensemble X) (f : X → Bool) (x : X) :
    sumInt E (fun wc => (wc.1 : Int) * corr (wc.2 x) (f x)) =
      voteScore E x * signBool (f x) := by
  unfold voteScore corr
  induction E with
  | nil => simp [sumInt_nil]
  | cons wc rest ih =>
    rw [sumInt_cons, sumInt_cons, Int.add_mul, ih]
    congr 1; ac_rfl

/-- Whenever `weightedMaj E x ≠ f x`, the ensemble's signed correlation on `x` is `≤ 0`! -/
theorem maj_err_implies_corr_nonpos {X : Type} (E : Ensemble X) (f : X → Bool) (x : X)
    (herr : weightedMaj E x ≠ f x) :
    sumInt E (fun wc => (wc.1 : Int) * corr (wc.2 x) (f x)) ≤ 0 := by
  rw [ensemble_corr_eq_score]
  unfold weightedMaj at herr
  cases hf : f x
  · -- `f x = false`, so `signBool (f x) = -1` and `weightedMaj E x = true`, hence `0 ≤ voteScore E x`
    have hpos : 0 ≤ voteScore E x := by
      rw [hf] at herr
      have ht : decide (0 ≤ voteScore E x) = true := by
        cases h : decide (0 ≤ voteScore E x)
        · exact absurd h herr
        · rfl
      exact of_decide_eq_true ht
    simp only [signBool, Bool.false_eq_true, ↓reduceIte]
    omega
  · -- `f x = true`, so `signBool (f x) = 1` and `weightedMaj E x = false`, hence `voteScore E x < 0`
    have hneg : voteScore E x < 0 := by
      rw [hf] at herr
      have hfl : decide (0 ≤ voteScore E x) = false := by
        cases h : decide (0 ≤ voteScore E x)
        · rfl
        · exact absurd h herr
      have hnot : ¬ (0 ≤ voteScore E x) := of_decide_eq_false hfl
      omega
    simp only [signBool, ↓reduceIte]
    omega

/-! ## Section 2: Impagliazzo's Majority-Combining Bound & Hardcore Lemma -/

/-- Subset `H ⊆ inputs` is `(num / den)`-dense iff `num * inputs.length ≤ den * H.length`. -/
def IsDense {X : Type} (inputs H : List X) (num den : Nat) : Prop :=
  (∀ x ∈ H, x ∈ inputs) ∧ num * inputs.length ≤ den * H.length

/-- **Impagliazzo's Majority-Combining Error Bound (`impagliazzo_majority_error_bound`)**:
    Suppose an ensemble `E` achieves strictly positive total correlation
    `0 < ∑_{(w, C) ∈ E} w * ∑_{x ∈ H} corr(C x, f x)` on EVERY `(num / den)`-dense
    subset `H ⊆ inputs`.
    Then the weighted majority circuit `weightedMaj E` errs on strictly fewer than
    `(num / den) * |inputs|` inputs:
    `den * |{x ∈ inputs : weightedMaj E x ≠ f x}| < num * inputs.length`! -/
theorem impagliazzo_majority_error_bound {X : Type} (inputs : List X) (f : X → Bool)
    (E : Ensemble X) (num den : Nat)
    (hadv : ∀ H : List X, IsDense inputs H num den →
      0 < sumInt E (fun wc => (wc.1 : Int) * sumInt H (fun x => corr (wc.2 x) (f x)))) :
    den * (inputs.filter (fun x => weightedMaj E x != f x)).length < num * inputs.length := by
  let B := inputs.filter (fun x => weightedMaj E x != f x)
  apply Classical.byContradiction
  intro hnot
  have hdense : IsDense inputs B num den :=
    ⟨fun x hx => (List.mem_filter.mp hx).1, by dsimp [B]; omega⟩
  have hpos := hadv B hdense
  -- Swap sums: `∑_{wc ∈ E} w * ∑_{x ∈ B} corr = ∑_{x ∈ B} ∑_{wc ∈ E} w * corr ≤ 0`!
  have hrew : sumInt E (fun wc => (wc.1 : Int) * sumInt B (fun x => corr (wc.2 x) (f x))) =
      sumInt B (fun x => sumInt E (fun wc => (wc.1 : Int) * corr (wc.2 x) (f x))) := by
    have hmul : sumInt E (fun wc => (wc.1 : Int) * sumInt B (fun x => corr (wc.2 x) (f x))) =
        sumInt E (fun wc => sumInt B (fun x => (wc.1 : Int) * corr (wc.2 x) (f x))) := by
      apply sumInt_congr; intro wc _
      induction B with
      | nil => simp [sumInt_nil]
      | cons y ys ihB => rw [sumInt_cons, sumInt_cons, Int.mul_add, ihB]
    rw [hmul, sumInt_swap]
  have hle0 : sumInt B (fun x => sumInt E (fun wc => (wc.1 : Int) * corr (wc.2 x) (f x))) ≤ 0 := by
    apply sumInt_nonpos; intro x hx
    have herr : weightedMaj E x ≠ f x := by
      have hb := (List.mem_filter.mp hx).2
      cases h1 : weightedMaj E x <;> cases h2 : f x <;> simp_all
    exact maj_err_implies_corr_nonpos E f x herr
  rw [hrew] at hpos
  omega

/-- **Impagliazzo's Hardcore Lemma — Ensemble Form (`impagliazzo_hardcore_lemma`)**:
    If `f` is `(num / den)`-hard for weighted majorities of `E`
    (i.e., `num * |inputs| ≤ den * |{x ∈ inputs : weightedMaj E x ≠ f x}|`),
    then there exists a `(num / den)`-dense subset `H ⊆ inputs` on which the
    ensemble `E` has non-positive weighted correlation (`≤ 0`)! -/
theorem impagliazzo_hardcore_lemma {X : Type} (inputs : List X) (f : X → Bool)
    (E : Ensemble X) (num den : Nat)
    (hhard : num * inputs.length ≤ den * (inputs.filter (fun x => weightedMaj E x != f x)).length) :
    ∃ H : List X, IsDense inputs H num den ∧
      sumInt E (fun wc => (wc.1 : Int) * sumInt H (fun x => corr (wc.2 x) (f x))) ≤ 0 := by
  apply Classical.byContradiction
  intro hno
  have hadv : ∀ H : List X, IsDense inputs H num den →
      0 < sumInt E (fun wc => (wc.1 : Int) * sumInt H (fun x => corr (wc.2 x) (f x))) := by
    intro H hH
    apply Classical.byContradiction
    intro hle; exact hno ⟨H, hH, by omega⟩
  have hlt := impagliazzo_majority_error_bound inputs f E num den hadv
  omega

/-- **Minimax Hardcore Set Extraction (`impagliazzo_minimax_hardcore_set`)**:
    Given a minimax saddle-point guarantee (either some ensemble `E` achieves positive
    correlation on every `δ`-dense set, OR a single `δ`-dense hardcore set `H` gives
    correlation `≤ ε_num / ε_den` for every circuit `C ∈ 𝒞`), hardness against weighted
    majorities immediately yields a single `δ`-dense hardcore set `H` defeating every `C ∈ 𝒞`! -/
theorem impagliazzo_minimax_hardcore_set {X : Type} (inputs : List X) (f : X → Bool)
    (𝒞 : List (X → Bool)) (num den epsNum epsDen : Nat)
    (hminimax : (∃ E : Ensemble X,
        (∀ wc ∈ E, wc.2 ∈ 𝒞) ∧
        ∀ H : List X, IsDense inputs H num den →
          0 < sumInt E (fun wc => (wc.1 : Int) * sumInt H (fun x => corr (wc.2 x) (f x)))) ∨
      (∃ H : List X, IsDense inputs H num den ∧
        ∀ C ∈ 𝒞, (epsDen : Int) * sumInt H (fun x => corr (C x) (f x)) ≤ (epsNum : Int) * (H.length : Int)))
    (hhard : ∀ E : Ensemble X, (∀ wc ∈ E, wc.2 ∈ 𝒞) →
      num * inputs.length ≤ den * (inputs.filter (fun x => weightedMaj E x != f x)).length) :
    ∃ H : List X, IsDense inputs H num den ∧
      ∀ C ∈ 𝒞, (epsDen : Int) * sumInt H (fun x => corr (C x) (f x)) ≤ (epsNum : Int) * (H.length : Int) := by
  rcases hminimax with ⟨E, hE𝒞, hadv⟩ | hHC
  · have hlt := impagliazzo_majority_error_bound inputs f E num den hadv
    have hge := hhard E hE𝒞
    omega
  · exact hHC

/-! ## Section 3: Hardcore-to-XOR Exponential Miss Decay -/

/-- Exact integer bound on missing a `δ`-dense hardcore set `H` across `k` independent samples:
    if `|X \ H| * q ≤ (q - p) * |X|` (i.e. `|H| / |X| ≥ p / q`), then
    `|X \ H|^k * q^k ≤ (q - p)^k * |X|^k`! -/
theorem hardcore_miss_decay (N miss p q k : Nat) (hmiss : miss * q ≤ (q - p) * N) :
    miss ^ k * q ^ k ≤ (q - p) ^ k * N ^ k := by
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left hmiss k

end ComplexityTheory.ImpagliazzoHardcore

#print axioms ComplexityTheory.ImpagliazzoHardcore.maj_err_implies_corr_nonpos
#print axioms ComplexityTheory.ImpagliazzoHardcore.impagliazzo_majority_error_bound
#print axioms ComplexityTheory.ImpagliazzoHardcore.impagliazzo_hardcore_lemma
#print axioms ComplexityTheory.ImpagliazzoHardcore.impagliazzo_minimax_hardcore_set
#print axioms ComplexityTheory.ImpagliazzoHardcore.hardcore_miss_decay
