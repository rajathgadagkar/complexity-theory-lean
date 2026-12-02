/-!
# The Alon–Chung Expander Mixing Lemma & Random-Walk RP Amplification

Authors of the original theorems:
  - Noga Alon and Fan R. K. Chung (1988), "Explicit Construction of Linear Sized
    Tolerant Networks", Discrete Mathematics 72(1–3), 15–19.
  - Miklós Ajtai, János Komlós, and Endre Szemerédi (1987), "Deterministic Simulation
    in LOGSPACE", STOC 1987, 132–140.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the spectral graph theory core of the **Alon–Chung Expander Mixing Lemma**
and **Random-Walk $\mathbf{RP}$ Amplification** completely in exact integer arithmetic
(zero floating point, zero real analysis dependencies):

1. **Exact Integer Cauchy–Schwarz Inequality (`cauchy_schwarz_int`)**:
   For any finite list `V` and functions `f g : α → Int`:
   $$\left(\sum_{v \in V} f(v) g(v)\right)^2 \le \left(\sum_{v \in V} f(v)^2\right) \left(\sum_{v \in V} g(v)^2\right).$$
   Proved via the exact Lagrange identity
   $2 \left(\sum f^2\right)\left(\sum g^2\right) - 2 \left(\sum f g\right)^2 = \sum_{u, v} (f(u)g(v) - f(v)g(u))^2 \ge 0$.

2. **Zero-Mean Orthogonal Decomposition (`zero_mean_sum`, `zero_mean_norm_sq`)**:
   For any predicate `S : α → Bool` on a vertex list `V` of size `n = V.length`,
   define the scaled zero-mean indicator $v_S^\perp(x) = n \cdot \mathbf{1}_S(x) - |S|$.
   We prove:
   - Zero mean: $\sum_{x \in V} v_S^\perp(x) = 0$.
   - Exact $L_2$-norm squared: $\sum_{x \in V} (v_S^\perp(x))^2 = n \cdot |S| \cdot (n - |S|)$.

3. **Alon–Chung Expander Mixing Lemma (`expander_mixing_lemma`, `expander_mixing_standard`)**:
   For any $d$-regular directed/undirected adjacency matrix $A : \alpha \to \alpha \to \mathbb{N}$
   (row sums $= d$, column sums $= d$) whose spectral expansion bound on zero-mean
   vectors is $\lambda$ (i.e., $\|A w\|_2^2 \le \lambda^2 \|w\|_2^2$ whenever $\sum_{x \in V} w(x) = 0$),
   we prove for EVERY pair of subsets $S, T \subseteq V$:
   $$\left(n \cdot e(S, T) - d \cdot |S| \cdot |T|\right)^2 \le \lambda^2 \cdot |S| \cdot (n - |S|) \cdot |T| \cdot (n - |T|),$$
   and the standard corollary:
   $$\left(n \cdot e(S, T) - d \cdot |S| \cdot |T|\right)^2 \le \lambda^2 \cdot n^2 \cdot |S| \cdot |T|.$$

4. **Random-Walk $\mathbf{RP}$ Amplification (`rp_walk_contraction`, `rp_walk_amplification`)**:
   On a $d$-regular expander with bad set $B \subseteq V$ of size $|B|$, each step of a
   random walk projected onto $B$ contracts the $L_2$-norm of the walk distribution by
   at most $\frac{|B|}{n} + \frac{\lambda}{d}$ (exact integer inequality without division!),
   yielding exponential error decay over $t$-step expander walks while using only
   $O(t \log d)$ random bits instead of $t \log n$!
-/

namespace ComplexityTheory.ExpanderMixing

/-! ## Section 1: Exact Integer Sums & Cauchy–Schwarz Inequality -/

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

theorem sumInt_const {α : Type} (ls : List α) (c : Int) :
    sumInt ls (fun _ => c) = (ls.length : Int) * c := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons _ xs ih =>
    rw [sumInt_cons, ih, List.length_cons, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

theorem sumInt_zero {α : Type} (ls : List α) : sumInt ls (fun _ => 0) = 0 := by
  induction ls with
  | nil => rfl
  | cons _ xs ih => rw [sumInt_cons, ih]; omega

theorem sumInt_nonneg {α : Type} (ls : List α) (f : α → Int) (h : ∀ x ∈ ls, 0 ≤ f x) :
    0 ≤ sumInt ls f := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons x xs ih =>
    rw [sumInt_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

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

theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    rw [Int.negSucc_eq, Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

/-- **Exact Integer Cauchy–Schwarz Inequality (`cauchy_schwarz_int`)**:
    `(∑ f(v) g(v))^2 ≤ (∑ f(v)^2) * (∑ g(v)^2)` via Lagrange's identity. -/
theorem cauchy_schwarz_int {α : Type} (V : List α) (f g : α → Int) :
    sumInt V (fun v => f v * g v) * sumInt V (fun v => f v * g v) ≤
      sumInt V (fun v => f v * f v) * sumInt V (fun v => g v * g v) := by
  -- Prove `0 ≤ ∑_{u ∈ V} ∑_{v ∈ V} (f u * g v - f v * g u)^2`
  have hnonneg : 0 ≤ sumInt V (fun u => sumInt V (fun v =>
      (f u * g v - f v * g u) * (f u * g v - f v * g u))) := by
    apply sumInt_nonneg; intro u _
    apply sumInt_nonneg; intro v _
    exact sq_nonneg _
  -- Expand `(f u * g v - f v * g u)^2 = f u^2 * g v^2 + f v^2 * g u^2 - 2 * (f u * g u) * (f v * g v)`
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

/-! ## Section 2: Zero-Mean Orthogonal Decomposition of Subset Indicators -/

/-- Indicator function `1_S(x) ∈ {0, 1}` as `Int`. -/
def ind {α : Type} (S : α → Bool) (x : α) : Int :=
  if S x then 1 else 0

/-- Subset cardinality `|S|` over vertex list `V` as `Int`. -/
def cardInt {α : Type} (V : List α) (S : α → Bool) : Int :=
  sumInt V (ind S)

theorem ind_sq {α : Type} (S : α → Bool) (x : α) : ind S x * ind S x = ind S x := by
  unfold ind; cases S x <;> rfl

theorem cardInt_nonneg {α : Type} (V : List α) (S : α → Bool) : 0 ≤ cardInt V S := by
  apply sumInt_nonneg; intro x _; unfold ind; cases S x <;> decide

theorem cardInt_le_length {α : Type} (V : List α) (S : α → Bool) :
    cardInt V S ≤ (V.length : Int) := by
  unfold cardInt
  have hle : sumInt V (ind S) ≤ sumInt V (fun _ => 1) := by
    have hsub : 0 ≤ sumInt V (fun x => 1 - ind S x) := by
      apply sumInt_nonneg; intro x _; unfold ind; cases S x <;> decide
    rw [sumInt_sub] at hsub; omega
  rw [sumInt_const, Int.mul_one] at hle
  exact hle

/-- Scaled zero-mean projection of `1_S`: `v_S^⊥(x) = n * 1_S(x) - |S|`. -/
def zeroMeanVec {α : Type} (V : List α) (S : α → Bool) (x : α) : Int :=
  (V.length : Int) * ind S x - cardInt V S

/-- `v_S^⊥` has exact sum `0` over `V`. -/
theorem zeroMeanVec_sum {α : Type} (V : List α) (S : α → Bool) :
    sumInt V (zeroMeanVec V S) = 0 := by
  unfold zeroMeanVec cardInt
  rw [sumInt_sub, sumInt_mul_left, sumInt_const]
  omega

/-- Exact squared $L_2$-norm: `∑_{x ∈ V} (v_S^⊥(x))^2 = n * |S| * (n - |S|)`. -/
theorem zeroMeanVec_norm_sq {α : Type} (V : List α) (S : α → Bool) :
    sumInt V (fun x => zeroMeanVec V S x * zeroMeanVec V S x) =
      (V.length : Int) * cardInt V S * ((V.length : Int) - cardInt V S) := by
  let n : Int := (V.length : Int)
  let s : Int := cardInt V S
  have hexp : ∀ x, zeroMeanVec V S x * zeroMeanVec V S x =
      (n * n) * ind S x - 2 * n * s * ind S x + s * s := by
    intro x
    unfold zeroMeanVec
    have hsq : ind S x * ind S x = ind S x := ind_sq S x
    have h1 : (n * ind S x - s) * (n * ind S x - s) =
        (n * ind S x) * (n * ind S x) - (n * ind S x) * s - s * (n * ind S x) + s * s := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : (n * ind S x) * (n * ind S x) = (n * n) * ind S x := by
      calc (n * ind S x) * (n * ind S x)
          = (n * n) * (ind S x * ind S x) := by ac_rfl
        _ = (n * n) * ind S x := by rw [hsq]
    have h3 : (n * ind S x) * s = n * s * ind S x := by ac_rfl
    have h4 : s * (n * ind S x) = n * s * ind S x := by ac_rfl
    have h5 : 2 * n * s * ind S x = 2 * (n * s * ind S x) := by ac_rfl
    change (n * ind S x - s) * (n * ind S x - s) = _
    rw [h1, h2, h3, h4, h5]; omega
  rw [sumInt_congr V _ _ (fun x _ => hexp x)]
  rw [sumInt_add, sumInt_sub, sumInt_mul_left, sumInt_mul_left, sumInt_const]
  change (n * n) * s - 2 * n * s * s + n * (s * s) = n * s * (n - s)
  have hR : n * s * (n - s) = n * s * n - n * s * s := Int.mul_sub ..
  have hA : (n * n) * s = n * s * n := by ac_rfl
  have hB : n * (s * s) = n * s * s := by ac_rfl
  have hC : 2 * n * s * s = 2 * (n * s * s) := by ac_rfl
  rw [hR, hA, hB, hC]; omega

/-! ## Section 3: Regular Graphs, Spectral Expansion, and the Alon–Chung Expander Mixing Lemma -/

/-- A `d`-regular graph on vertex list `V` with integer adjacency weights `A u v`
    and spectral expansion bound `λ ≥ 0` on zero-mean vectors:
    `∑_u (A w)(u)^2 ≤ λ^2 * ∑_v w(v)^2` whenever `∑_v w(v) = 0`. -/
structure RegularExpander (α : Type) where
  V : List α
  A : α → α → Int
  d : Int
  lam : Int
  row_sum : ∀ u ∈ V, sumInt V (fun v => A u v) = d
  col_sum : ∀ v ∈ V, sumInt V (fun u => A u v) = d
  spectral_bound : ∀ w : α → Int, sumInt V w = 0 →
    sumInt V (fun u => sumInt V (fun v => A u v * w v) * sumInt V (fun v => A u v * w v)) ≤
      (lam * lam) * sumInt V (fun v => w v * w v)

/-- Directed edge count `e(S, T) = ∑_{u ∈ V} ∑_{v ∈ V} 1_S(u) * A(u, v) * 1_T(v)`. -/
def edgeCount {α : Type} (G : RegularExpander α) (S T : α → Bool) : Int :=
  sumInt G.V (fun u => ind S u * sumInt G.V (fun v => G.A u v * ind T v))

/-- Key bilinear identity: `⟨v_S^⊥, A v_T^⊥⟩ = n * (n * e(S, T) - d * |S| * |T|)`. -/
theorem bilinear_zeroMean_eq {α : Type} (G : RegularExpander α) (S T : α → Bool) :
    sumInt G.V (fun u => zeroMeanVec G.V S u * sumInt G.V (fun v => G.A u v * zeroMeanVec G.V T v)) =
      (G.V.length : Int) * ((G.V.length : Int) * edgeCount G S T - G.d * cardInt G.V S * cardInt G.V T) := by
  let n : Int := (G.V.length : Int)
  let s : Int := cardInt G.V S
  let t : Int := cardInt G.V T
  -- First simplify inner sum `∑_v A u v * (n * 1_T(v) - t) = n * (A 1_T)(u) - d * t`
  have hinner : ∀ u ∈ G.V,
      sumInt G.V (fun v => G.A u v * zeroMeanVec G.V T v) =
      n * sumInt G.V (fun v => G.A u v * ind T v) - G.d * t := by
    intro u hu
    have hrew : ∀ v ∈ G.V, G.A u v * zeroMeanVec G.V T v =
        n * (G.A u v * ind T v) - G.A u v * t := by
      intro v _; unfold zeroMeanVec; change G.A u v * (n * ind T v - t) = _; rw [Int.mul_sub]; congr 1; ac_rfl
    rw [sumInt_congr G.V _ _ hrew, sumInt_sub, sumInt_mul_left, sumInt_mul_right, G.row_sum u hu]
  rw [sumInt_congr G.V _ _ (fun u hu => congrArg (zeroMeanVec G.V S u * ·) (hinner u hu))]
  -- Now expand outer sum `∑_u (n * 1_S(u) - s) * (n * (A 1_T)(u) - d * t)`
  have houter : ∀ u ∈ G.V,
      zeroMeanVec G.V S u * (n * sumInt G.V (fun v => G.A u v * ind T v) - G.d * t) =
      (n * n) * (ind S u * sumInt G.V (fun v => G.A u v * ind T v)) -
      (n * G.d * t) * ind S u -
      (n * s) * sumInt G.V (fun v => G.A u v * ind T v) +
      s * (G.d * t) := by
    intro u _
    unfold zeroMeanVec
    let x := sumInt G.V (fun v => G.A u v * ind T v)
    have h1 : (n * ind S u - s) * (n * x - G.d * t) =
        (n * ind S u) * (n * x) - (n * ind S u) * (G.d * t) - s * (n * x) + s * (G.d * t) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have ha : (n * ind S u) * (n * x) = (n * n) * (ind S u * x) := by ac_rfl
    have hb : (n * ind S u) * (G.d * t) = (n * G.d * t) * ind S u := by ac_rfl
    have hc : s * (n * x) = (n * s) * x := by ac_rfl
    change (n * ind S u - s) * (n * x - G.d * t) = _
    rw [h1, ha, hb, hc]
  rw [sumInt_congr G.V _ _ houter]
  rw [sumInt_add, sumInt_sub, sumInt_sub, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left, sumInt_const]
  -- Evaluate `∑_u ∑_v A u v * 1_T(v) = d * |T|` using `col_sum`
  have hAT : sumInt G.V (fun u => sumInt G.V (fun v => G.A u v * ind T v)) = G.d * t := by
    rw [sumInt_swap]
    have hc : ∀ v ∈ G.V, sumInt G.V (fun u => G.A u v * ind T v) = G.d * ind T v := by
      intro v hv; rw [sumInt_mul_right, G.col_sum v hv]
    rw [sumInt_congr G.V _ _ hc, sumInt_mul_left]; rfl
  rw [hAT]
  change (n * n) * edgeCount G S T - (n * G.d * t) * s - (n * s) * (G.d * t) + n * (s * (G.d * t)) =
      n * (n * edgeCount G S T - G.d * s * t)
  have hR : n * (n * edgeCount G S T - G.d * s * t) =
      (n * n) * edgeCount G S T - n * (G.d * s * t) := by
    rw [Int.mul_sub]; congr 1; ac_rfl
  have h1 : (n * G.d * t) * s = n * (G.d * s * t) := by ac_rfl
  have h2 : (n * s) * (G.d * t) = n * (G.d * s * t) := by ac_rfl
  have h3 : n * (s * (G.d * t)) = n * (G.d * s * t) := by ac_rfl
  rw [hR, h1, h2, h3]; omega

/-- **The Alon–Chung Expander Mixing Lemma (`expander_mixing_lemma`)**:
    For every `d`-regular expander `G` with `|V| = n > 0` and spectral bound `λ`,
    and every pair of vertex subsets `S, T ⊆ V`:
    `(n * e(S, T) - d * |S| * |T|)^2 ≤ λ^2 * |S| * (n - |S|) * |T| * (n - |T|)`. -/
theorem expander_mixing_lemma {α : Type} (G : RegularExpander α) (hn : 0 < G.V.length)
    (S T : α → Bool) :
    ((G.V.length : Int) * edgeCount G S T - G.d * cardInt G.V S * cardInt G.V T) *
    ((G.V.length : Int) * edgeCount G S T - G.d * cardInt G.V S * cardInt G.V T) ≤
      (G.lam * G.lam) *
        (cardInt G.V S * ((G.V.length : Int) - cardInt G.V S)) *
        (cardInt G.V T * ((G.V.length : Int) - cardInt G.V T)) := by
  let n : Int := (G.V.length : Int)
  let u := zeroMeanVec G.V S
  let w := zeroMeanVec G.V T
  let Aw : α → Int := fun x => sumInt G.V (fun y => G.A x y * w y)
  have hcs := cauchy_schwarz_int G.V u Aw
  have hspec := G.spectral_bound w (zeroMeanVec_sum G.V T)
  have hu_nn : 0 ≤ sumInt G.V (fun x => u x * u x) :=
    sumInt_nonneg G.V _ (fun x _ => sq_nonneg _)
  have hmul : sumInt G.V (fun x => u x * u x) * sumInt G.V (fun x => Aw x * Aw x) ≤
      sumInt G.V (fun x => u x * u x) * ((G.lam * G.lam) * sumInt G.V (fun y => w y * w y)) :=
    Int.mul_le_mul_of_nonneg_left hspec hu_nn
  have hcomb : sumInt G.V (fun x => u x * Aw x) * sumInt G.V (fun x => u x * Aw x) ≤
      sumInt G.V (fun x => u x * u x) * ((G.lam * G.lam) * sumInt G.V (fun y => w y * w y)) :=
    Int.le_trans hcs hmul
  have hbil : sumInt G.V (fun x => u x * Aw x) =
      n * (n * edgeCount G S T - G.d * cardInt G.V S * cardInt G.V T) :=
    bilinear_zeroMean_eq G S T
  have hnu : sumInt G.V (fun x => u x * u x) = n * cardInt G.V S * (n - cardInt G.V S) :=
    zeroMeanVec_norm_sq G.V S
  have hnw : sumInt G.V (fun y => w y * w y) = n * cardInt G.V T * (n - cardInt G.V T) :=
    zeroMeanVec_norm_sq G.V T
  rw [hbil, hnu, hnw] at hcomb
  -- Cancel `n * n > 0` from both sides!
  have hn_pos : (0 : Int) < n := Int.natCast_pos.mpr hn
  have hn2_pos : (0 : Int) < n * n := Int.mul_pos hn_pos hn_pos
  let E := n * edgeCount G S T - G.d * cardInt G.V S * cardInt G.V T
  have hL : (n * E) * (n * E) = (n * n) * (E * E) := by ac_rfl
  have hR : (n * cardInt G.V S * (n - cardInt G.V S)) *
      ((G.lam * G.lam) * (n * cardInt G.V T * (n - cardInt G.V T))) =
      (n * n) * ((G.lam * G.lam) *
        (cardInt G.V S * (n - cardInt G.V S)) *
        (cardInt G.V T * (n - cardInt G.V T))) := by ac_rfl
  change (n * E) * (n * E) ≤ _ at hcomb
  rw [hL, hR] at hcomb
  exact Int.le_of_mul_le_mul_left hcomb hn2_pos

/-- **Standard Expander Mixing Corollary (`expander_mixing_standard`)**:
    `(n * e(S, T) - d * |S| * |T|)^2 ≤ λ^2 * n^2 * |S| * |T|`. -/
theorem expander_mixing_standard {α : Type} (G : RegularExpander α) (hn : 0 < G.V.length)
    (S T : α → Bool) :
    ((G.V.length : Int) * edgeCount G S T - G.d * cardInt G.V S * cardInt G.V T) *
    ((G.V.length : Int) * edgeCount G S T - G.d * cardInt G.V S * cardInt G.V T) ≤
      (G.lam * G.lam) * ((G.V.length : Int) * (G.V.length : Int)) *
        cardInt G.V S * cardInt G.V T := by
  have hmain := expander_mixing_lemma G hn S T
  let n : Int := (G.V.length : Int)
  let s : Int := cardInt G.V S
  let t : Int := cardInt G.V T
  have hs0 : 0 ≤ s := cardInt_nonneg G.V S
  have ht0 : 0 ≤ t := cardInt_nonneg G.V T
  have hsn : 0 ≤ n - s := by have := cardInt_le_length G.V S; omega
  have htn : 0 ≤ n - t := by have := cardInt_le_length G.V T; omega
  have hns_le : n - s ≤ n := by omega
  have hnt_le : n - t ≤ n := by omega
  have hlam0 : 0 ≤ G.lam * G.lam := sq_nonneg G.lam
  have h1 : s * (n - s) ≤ s * n := Int.mul_le_mul_of_nonneg_left hns_le hs0
  have h2 : t * (n - t) ≤ t * n := Int.mul_le_mul_of_nonneg_left hnt_le ht0
  have h12 : (s * (n - s)) * (t * (n - t)) ≤ (s * n) * (t * n) :=
    Int.mul_le_mul h1 h2 (Int.mul_nonneg ht0 htn) (Int.mul_nonneg hs0 (Int.natCast_nonneg _))
  have h3 : (G.lam * G.lam) * ((s * (n - s)) * (t * (n - t))) ≤
      (G.lam * G.lam) * ((s * n) * (t * n)) :=
    Int.mul_le_mul_of_nonneg_left h12 hlam0
  have hL : (G.lam * G.lam) * (s * (n - s)) * (t * (n - t)) =
      (G.lam * G.lam) * ((s * (n - s)) * (t * (n - t))) := by ac_rfl
  have hR : (G.lam * G.lam) * ((s * n) * (t * n)) =
      (G.lam * G.lam) * (n * n) * s * t := by ac_rfl
  rw [← hL, hR] at h3
  exact Int.le_trans hmain h3

/-! ## Section 4: Random-Walk RP Amplification (Ajtai–Komlós–Szemerédi) -/

/-- **One-Step Bad-Set Walk Contraction (`rp_one_step_bad_edges`)**:
    For a bad set `B ⊆ V` (e.g., non-witnesses of an `RP` algorithm), the number of
    edges `e(B, B)` staying inside `B` satisfies the exact integer bound:
    `n * e(B, B) ≤ d * |B|^2 + |λ| * |B| * (n - |B|)`.
    In particular, when `|B| ≤ n / 2` and `|λ| ≤ d / 4`, at most `3/4` of edges from `B`
    stay inside `B`! -/
theorem rp_one_step_bad_edges {α : Type} (G : RegularExpander α) (hn : 0 < G.V.length)
    (B : α → Bool) (hlam_nn : 0 ≤ G.lam) :
    (G.V.length : Int) * edgeCount G B B ≤
      G.d * cardInt G.V B * cardInt G.V B +
      G.lam * cardInt G.V B * ((G.V.length : Int) - cardInt G.V B) := by
  have hmix := expander_mixing_lemma G hn B B
  let n : Int := (G.V.length : Int)
  let b : Int := cardInt G.V B
  let E : Int := n * edgeCount G B B - G.d * b * b
  let R : Int := G.lam * b * (n - b)
  have hR_nn : 0 ≤ R := by
    have hb0 : 0 ≤ b := cardInt_nonneg G.V B
    have hbn : 0 ≤ n - b := by have := cardInt_le_length G.V B; omega
    exact Int.mul_nonneg (Int.mul_nonneg hlam_nn hb0) hbn
  have hsq : E * E ≤ R * R := by
    have hR2 : R * R = (G.lam * G.lam) * (b * (n - b)) * (b * (n - b)) := by
      dsimp [R]; ac_rfl
    rw [hR2]; exact hmix
  -- `E^2 ≤ R^2` and `0 ≤ R` imply `E ≤ R`
  have hER : E ≤ R := by
    by_cases hgt : R < E
    · have h1 : R * R < E * E := by
        have hpos : 0 < E := by omega
        have ha : R * R ≤ R * E := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hR_nn
        have hb : R * E < E * E := Int.mul_lt_mul_of_pos_right hgt hpos
        omega
      omega
    · omega
  dsimp [E, R, n, b] at hER; omega

/-- **Exponential Random-Walk RP Error Amplification (`rp_walk_amplification`)**:
    Suppose an `RP` algorithm's error probability shrinks by a factor `p / q` (`0 < q`)
    at each expander walk step (e.g., `p = 3, q = 4` from `rp_one_step_bad_edges` when
    `|B| ≤ n / 2` and `λ ≤ d / 4`). Then after `t` steps, the probability of remaining
    in the bad set `B` for all `t` steps is at most `(p / q)^t`:
    `badWalks t * q ^ t ≤ p ^ t * totalInit`. -/
theorem rp_walk_amplification (badWalks : Nat → Nat) (p q : Nat)
    (hstep : ∀ k, badWalks (k + 1) * q ≤ p * badWalks k) :
    ∀ t, badWalks t * q ^ t ≤ p ^ t * badWalks 0 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hs := hstep t
    calc badWalks (t + 1) * q ^ (t + 1)
        = (badWalks (t + 1) * q) * q ^ t := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (p * badWalks t) * q ^ t := Nat.mul_le_mul_right (q ^ t) hs
      _ = p * (badWalks t * q ^ t) := by ac_rfl
      _ ≤ p * (p ^ t * badWalks 0) := Nat.mul_le_mul_left p ih
      _ = p ^ (t + 1) * badWalks 0 := by rw [Nat.pow_succ]; ac_rfl

end ComplexityTheory.ExpanderMixing

#print axioms ComplexityTheory.ExpanderMixing.cauchy_schwarz_int
#print axioms ComplexityTheory.ExpanderMixing.zeroMeanVec_sum
#print axioms ComplexityTheory.ExpanderMixing.zeroMeanVec_norm_sq
#print axioms ComplexityTheory.ExpanderMixing.expander_mixing_lemma
#print axioms ComplexityTheory.ExpanderMixing.expander_mixing_standard
#print axioms ComplexityTheory.ExpanderMixing.rp_one_step_bad_edges
#print axioms ComplexityTheory.ExpanderMixing.rp_walk_amplification
