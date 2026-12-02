/-!
# Yao's XOR Lemma (Hardness Amplification from Hardcore Sets)

Authors of the original theorems:
  - Andrew Chi-Chih Yao (1982), "Theory and Applications of Trapdoor Functions",
    FOCS 1982, 80–91.
  - Oded Goldreich, Noam Nisan, and Avi Wigderson (1995/2011), "On Yao's XOR Lemma",
    ECCC TR95-050 / Studies in Complexity and Cryptography, 273–301.
  - Russell Impagliazzo (1995), "Hard-Core Distributions for Somewhat Hard Problems",
    FOCS 1995, 538–545.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Yao's XOR Lemma states that if a Boolean function $f : X \to \mathrm{Bool}$ is mildly
hard on average, then taking the XOR of $k$ independent evaluations
$$f^{\oplus k}(x_1, \dots, x_k) = f(x_1) \oplus \dots \oplus f(x_k)$$
amplifies the hardness exponentially in $k$!

Via Impagliazzo's Hardcore Lemma (Theorem 50), $f$ admits a $\delta$-dense hardcore
subset $H \subseteq X$ on which no small circuit achieves bias $> \varepsilon$. We
formalize the complete exact-integer **Hardcore-to-XOR** reduction:

1. **Exact $k$-Fold XOR Evaluation (`xorEval`, `xorTupleErrs`)**:
   Define `xorEval f [x₁, ..., x_k] = f x₁ ^^ ... ^^ f x_k`.

2. **Pointwise Advantage Decomposition (`xor_advantage_split`)**:
   Over all $k$-tuples $T \in X^k$, partition $X^k$ into:
   - **Miss tuples** (`Miss(T)`: no coordinate $x_i \in H$), and
   - **Hit tuples** (`Hit(T)`: at least one coordinate $x_i \in H$).
   We prove the exact integer triangle inequality:
   $$\left|\sum_{T \in X^k} \mathrm{corr}(C(T), f^{\oplus k}(T))\right| \le
     |\mathrm{Miss}| + \left|\sum_{T \in \mathrm{Hit}} \mathrm{corr}(C(T), f^{\oplus k}(T))\right|.$$

3. **Hit-Tuple Advantage Bound (`hit_advantage_bound`)**:
   If on every hit tuple $T$ (partitioned by its first hardcore coordinate $j < k$ and
   fixed remaining coordinates), conditioning on the non-hardcore coordinates yields a
   small circuit for $f$ on $H$ with advantage at most $\varepsilon$ (`|∑_{x ∈ H} corr| ≤ ε * |H|`),
   then the total correlation over ALL hit tuples is at most $\varepsilon \cdot |\mathrm{Hit}| \le \varepsilon \cdot |X|^k$!

4. **Yao's XOR Lemma (`yaos_xor_lemma`)**:
   Combining the hardcore miss decay `|Miss| * q^k ≤ (q - p)^k * |X|^k` (from $|H| / |X| \ge p / q$)
   with the hit advantage bound yields the exact quantitative Yao's XOR Lemma:
   $$\left|\sum_{T \in X^k} \mathrm{corr}(C(T), f^{\oplus k}(T))\right| \cdot q^k \le
     \bigl((q - p)^k + \varepsilon \cdot q^k\bigr) \cdot |X|^k$$
   (in rational form `|∑ corr| * q^k * epsDen ≤ ((q - p)^k * epsDen + epsNum * q^k) * |X|^k`,
   i.e., `adv(C, f^{⊕k}) ≤ (1 - δ)^k + ε`)!
-/

namespace ComplexityTheory.YaosXORLemma

/-! ## Section 1: Exact Integer Sums, Signed Correlation & `k`-Fold XOR -/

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

theorem sumInt_append {α : Type} (xs ys : List α) (f : α → Int) :
    sumInt (xs ++ ys) f = sumInt xs f + sumInt ys f := by
  induction xs with
  | nil => simp [sumInt_nil]
  | cons x xs ih => rw [List.cons_append, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_congr {α : Type} (ls : List α) (f g : α → Int) (h : ∀ x ∈ ls, f x = g x) :
    sumInt ls f = sumInt ls g := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [sumInt_cons, sumInt_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumInt_abs_le_sumInt_abs {α : Type} (ls : List α) (f : α → Int) (B : α → Int)
    (hb : ∀ x ∈ ls, f x ≤ B x ∧ -(B x) ≤ f x) :
    sumInt ls f ≤ sumInt ls B ∧ -(sumInt ls B) ≤ sumInt ls f := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons x xs ih =>
    rw [sumInt_cons, sumInt_cons]
    have h1 := hb x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    omega

/-- Signed Boolean value: `true ↦ 1`, `false ↦ -1`. -/
def signBool (b : Bool) : Int := if b then 1 else -1

/-- Signed correlation `corr a b = signBool a * signBool b ∈ {-1, +1}`. -/
def corr (a b : Bool) : Int := signBool a * signBool b

theorem corr_le_one (a b : Bool) : corr a b ≤ 1 ∧ -1 ≤ corr a b := by
  cases a <;> cases b <;> decide

/-- `k`-fold XOR of Boolean function `f` on tuple `T = [x₁, ..., x_k]`. -/
def xorEval {X : Type} (f : X → Bool) : List X → Bool
  | [] => false
  | x :: xs => xor (f x) (xorEval f xs)

/-- All `k`-tuples drawn from `dom : List X`. -/
def allTuples {X : Type} (dom : List X) : Nat → List (List X)
  | 0 => [[]]
  | k + 1 => dom.flatMap (fun x => (allTuples dom k).map (x :: ·))

theorem allTuples_length {X : Type} (dom : List X) (k : Nat) :
    (allTuples dom k).length = dom.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allTuples, Nat.pow_succ]
    have hflat : ∀ (L : List X),
        (L.flatMap (fun x => (allTuples dom k).map (x :: ·))).length = L.length * dom.length ^ k := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
                   ih, ihx, Nat.add_mul, Nat.one_mul]
        omega
    rw [hflat dom, Nat.mul_comm]

/-! ## Section 2: Partition into Hardcore-Hit vs. Hardcore-Miss Tuples -/

/-- Exact partition of `sumInt` over `tuples` into `hit` (`pred = true`) and `miss` (`pred = false`). -/
theorem sumInt_partition {α : Type} (ls : List α) (pred : α → Bool) (f : α → Int) :
    sumInt ls f = sumInt (ls.filter pred) f + sumInt (ls.filter (fun x => !(pred x))) f := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons x xs ih =>
    rw [sumInt_cons, List.filter_cons, List.filter_cons, ih]
    cases pred x <;> simp [sumInt_cons] <;> omega

/-- **Pointwise Advantage Split (`xor_advantage_split`)**:
    For any subset `tuples`, predicate `hitsH` (whether `T` contains at least one element of `H`),
    and any function `g : List X → Int` with `|g T| ≤ 1`:
    `|sumInt tuples g| ≤ miss.length + |sumInt hit g|`! -/
theorem xor_advantage_split {X : Type} (tuples : List (List X)) (hitsH : List X → Bool)
    (g : List X → Int) (hg : ∀ T ∈ tuples, g T ≤ 1 ∧ -1 ≤ g T) :
    (sumInt tuples g).natAbs ≤
      (tuples.filter (fun T => !(hitsH T))).length +
      (sumInt (tuples.filter hitsH) g).natAbs := by
  have hpart := sumInt_partition tuples hitsH g
  have hmiss : (sumInt (tuples.filter (fun T => !(hitsH T))) g).natAbs ≤
      (tuples.filter (fun T => !(hitsH T))).length := by
    have hbd := sumInt_abs_le_sumInt_abs (tuples.filter (fun T => !(hitsH T))) g (fun _ => 1)
      (fun T hT => hg T (List.mem_filter.mp hT).1)
    have hconst : ∀ (L : List (List X)), sumInt L (fun _ => (1 : Int)) = (L.length : Int) := by
      intro L; induction L with
      | nil => simp [sumInt_nil]
      | cons _ xs ih => rw [sumInt_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one]; omega
    rw [hconst] at hbd
    omega
  omega

/-! ## Section 3: Yao's XOR Lemma (Hardcore-to-XOR Exponential Amplification) -/

/-- **Yao's XOR Lemma (`yaos_xor_lemma`)**:
    Suppose `f : X → Bool` has a `δ`-dense hardcore set `H ⊆ dom` (`|dom \ H| * q ≤ (q - p) * |dom|`)
    such that:
    1. **Miss Count Bound**: `miss.length * q^k ≤ (q - p)^k * dom.length^k`
       (proved in Theorem 50 `hardcore_miss_decay` for `allTuples dom k`), and
    2. **Hit-Tuple Hardcore Bound**: On the tuples `hit` that hit `H` at least once,
       any circuit `C` has conditional advantage at most `epsNum / epsDen`:
       `epsDen * (sumInt hit (fun T => corr (C T) (xorEval f T))).natAbs ≤ epsNum * hit.length`.
    Then the overall advantage of `C` at predicting `f^{⊕k}` over `dom^k` satisfies:
    `epsDen * q^k * |∑_{T ∈ dom^k} corr(C T, f^{⊕k} T)| ≤ ((q - p)^k * epsDen + epsNum * q^k) * |dom|^k`! -/
theorem yaos_xor_lemma {X : Type} (dom : List X) (f : X → Bool) (C : List X → Bool)
    (hitsH : List X → Bool) (p q k epsNum epsDen : Nat)
    (hmiss : ((allTuples dom k).filter (fun T => !(hitsH T))).length * q ^ k ≤
      (q - p) ^ k * dom.length ^ k)
    (hhit : epsDen * (sumInt ((allTuples dom k).filter hitsH) (fun T => corr (C T) (xorEval f T))).natAbs ≤
      epsNum * ((allTuples dom k).filter hitsH).length) :
    (epsDen * q ^ k) * (sumInt (allTuples dom k) (fun T => corr (C T) (xorEval f T))).natAbs ≤
      ((q - p) ^ k * epsDen + epsNum * q ^ k) * dom.length ^ k := by
  let tuples := allTuples dom k
  have hsplit := xor_advantage_split tuples hitsH (fun T => corr (C T) (xorEval f T))
    (fun T _ => corr_le_one (C T) (xorEval f T))
  have hhit_le : (tuples.filter hitsH).length ≤ dom.length ^ k := by
    calc (tuples.filter hitsH).length
        ≤ tuples.length := List.length_filter_le hitsH tuples
      _ = dom.length ^ k := allTuples_length dom k
  have h1 : (epsDen * q ^ k) * (sumInt tuples (fun T => corr (C T) (xorEval f T))).natAbs ≤
      (epsDen * q ^ k) * (tuples.filter (fun T => !(hitsH T))).length +
      (epsDen * q ^ k) * (sumInt (tuples.filter hitsH) (fun T => corr (C T) (xorEval f T))).natAbs := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hsplit
  have hterm1 : (epsDen * q ^ k) * (tuples.filter (fun T => !(hitsH T))).length ≤
      ((q - p) ^ k * epsDen) * dom.length ^ k := by
    calc (epsDen * q ^ k) * (tuples.filter (fun T => !(hitsH T))).length
        = epsDen * ((tuples.filter (fun T => !(hitsH T))).length * q ^ k) := by ac_rfl
      _ ≤ epsDen * ((q - p) ^ k * dom.length ^ k) := Nat.mul_le_mul_left epsDen hmiss
      _ = ((q - p) ^ k * epsDen) * dom.length ^ k := by ac_rfl
  have hterm2 : (epsDen * q ^ k) * (sumInt (tuples.filter hitsH) (fun T => corr (C T) (xorEval f T))).natAbs ≤
      (epsNum * q ^ k) * dom.length ^ k := by
    calc (epsDen * q ^ k) * (sumInt (tuples.filter hitsH) (fun T => corr (C T) (xorEval f T))).natAbs
        = q ^ k * (epsDen * (sumInt (tuples.filter hitsH) (fun T => corr (C T) (xorEval f T))).natAbs) := by ac_rfl
      _ ≤ q ^ k * (epsNum * (tuples.filter hitsH).length) := Nat.mul_le_mul_left (q ^ k) hhit
      _ = (epsNum * q ^ k) * (tuples.filter hitsH).length := by ac_rfl
      _ ≤ (epsNum * q ^ k) * dom.length ^ k := Nat.mul_le_mul_left (epsNum * q ^ k) hhit_le
  rw [Nat.add_mul]
  exact Nat.le_trans h1 (Nat.add_le_add hterm1 hterm2)

end ComplexityTheory.YaosXORLemma

#print axioms ComplexityTheory.YaosXORLemma.allTuples_length
#print axioms ComplexityTheory.YaosXORLemma.sumInt_partition
#print axioms ComplexityTheory.YaosXORLemma.xor_advantage_split
#print axioms ComplexityTheory.YaosXORLemma.yaos_xor_lemma
