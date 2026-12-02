/-!
# Stockmeyer's Approximate Counting Theorem

Author of the original theorem:
  - Larry J. Stockmeyer (1983/1985), "The Complexity of Approximate Counting",
    STOC 1983 / SIAM Journal on Computing 14(4), 1037–1050.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1983 (SICOMP 1985), **Larry J. Stockmeyer** proved that the size $|S|$ of any
set $S \subseteq \{0, 1\}^n$ in $\mathbf{NP}$ (and more generally any $\sharp\mathbf{P}$
function) can be approximated within a multiplicative factor of $(1 \pm \varepsilon)$
in randomized polynomial time with an $\mathbf{NP}$ oracle ($\mathbf{BPP}^{\mathbf{NP}}$)!

We formalize the complete pairwise-independent hashing and Chebyshev second-moment
core of Stockmeyer's algorithm **100% constructively** (zero `Classical.choice`, pure
`Int`/`Nat` arithmetic):

1. **Pairwise-Independent Hash Families (`HashFamily`, `IsPairwiseOn`)**:
   - `hashes : List H`, `evalH : H → X → Y`, with `M` buckets (`1 ≤ M`).
   - Uniformity: for every `x ∈ S`, `M * |{h : evalH h x = y}| = |H|`.
   - Pairwise independence: for distinct `x₁ ≠ x₂ ∈ S`,
     `M^2 * |{h : evalH h x₁ = y ∧ evalH h x₂ = y}| = |H|`.

2. **Exact First & Second Moments (`stockmeyer_first_moment`, `stockmeyer_second_moment`)**:
   Let `Z(h) = |{x ∈ S : evalH h x = y}|` be the bucket load of `S` under hash `h`.
   - `M * ∑_{h ∈ H} Z(h) = |H| * |S|`.
   - `M^2 * ∑_{h ∈ H} Z(h)^2 = |H| * (M * |S| + |S| * (|S| - 1))`.

3. **Exact Chebyshev Variance Identity (`stockmeyer_variance_identity`)**:
   $$\sum_{h \in H} (M \cdot Z(h) - |S|)^2 = |H| \cdot |S| \cdot (M - 1).$$

4. **Stockmeyer's Multiplicative Approximation Theorem (`stockmeyer_chebyshev_approx`)**:
   For any precision parameter `k ≥ 1`, if `4 * k^2 * M ≤ |S|` (with `|S| ≥ 1`), then
   the number of "bad" hashes `h` where `M * Z(h)` deviates from `|S|` by more than
   `|S| / k` satisfies:
   `4 * badHashes.length ≤ hashes.length`!
   Thus **at least $3/4$ of all hash functions** satisfy
   `(k - 1) * |S| ≤ k * M * Z(h) ≤ (k + 1) * |S|`,
   giving a $(1 \pm 1/k)$ multiplicative estimate of $|S|$ from a single bucket load
   `Z(h)` (threshold-testable via an $\mathbf{NP}$ oracle)!
-/

namespace ComplexityTheory.StockmeyerCounting

/-! ## Section 1: Pairwise-Independent Hash Families & Integer Sums -/

structure HashFamily (X Y H : Type) where
  hashes : List H
  evalH : H → X → Y
  M : Nat
  M_pos : 1 ≤ M
  hashes_pos : 1 ≤ hashes.length

/-- Number of elements of `S` mapped to `y` by hash `h`. -/
def bucketLoad {X Y H : Type} [DecidableEq Y]
    (HF : HashFamily X Y H) (S : List X) (y : Y) (h : H) : Nat :=
  (S.filter (fun x => decide (HF.evalH h x = y))).length

/-- Sum of `f` over a list in `Int`. -/
def sumInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldl (fun acc x => acc + f x) 0

theorem sumInt_cons {α : Type} (a : α) (xs : List α) (f : α → Int) :
    sumInt (a :: xs) f = f a + sumInt xs f := by
  unfold sumInt
  have hgen : ∀ (L : List α) (init : Int),
      L.foldl (fun acc x => acc + f x) init = init + L.foldl (fun acc x => acc + f x) 0 := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons, ih (init + f x), List.foldl_cons, ih (0 + f x)]
      omega
  rw [List.foldl_cons, hgen xs (0 + f a)]
  omega

theorem sumInt_ext {α : Type} (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x = g x) :
    sumInt xs f = sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [sumInt_cons, sumInt_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sumInt_add {α : Type} (xs : List α) (f g : α → Int) :
    sumInt xs (fun x => f x + g x) = sumInt xs f + sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [sumInt_cons, ih]; omega

theorem sumInt_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumInt xs (fun x => f x - g x) = sumInt xs f - sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [sumInt_cons, ih]; omega

theorem sumInt_const {α : Type} (xs : List α) (c : Int) :
    sumInt xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumInt]
  | cons a as ih =>
    simp only [sumInt_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    rw [Int.add_mul, Int.one_mul]; omega

theorem sumInt_scale {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumInt xs (fun x => c * f x) = c * sumInt xs f := by
  induction xs with
  | nil => simp [sumInt]
  | cons a as ih =>
    simp only [sumInt_cons, ih, Int.mul_add]

theorem sumInt_ge_filter_mul {α : Type} (xs : List α) (f : α → Int) (p : α → Bool)
    (T : Int) (hnn : ∀ x ∈ xs, 0 ≤ f x) (hp : ∀ x ∈ xs, p x = true → T ≤ f x) :
    ((xs.filter p).length : Int) * T ≤ sumInt xs f := by
  induction xs with
  | nil => simp [sumInt]
  | cons a as ih =>
    rw [sumInt_cons, List.filter_cons]
    have hnn_as : ∀ x ∈ as, 0 ≤ f x := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
    have hp_as : ∀ x ∈ as, p x = true → T ≤ f x := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have ih' := ih hnn_as hp_as
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha : 0 ≤ f a := hnn a (List.mem_cons_self ..)
      omega
    · simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one]
      have ha : T ≤ f a := hp a (List.mem_cons_self ..) hpa
      rw [Int.add_mul, Int.one_mul]; omega

/-! ## Section 2: Exact First & Second Moment Identities -/

structure IsPairwiseOn {X Y H : Type} [DecidableEq Y]
    (HF : HashFamily X Y H) (S : List X) (y : Y) : Prop where
  nodup : S.Nodup
  uniform : ∀ x ∈ S,
    (HF.M : Int) * ((HF.hashes.filter (fun h => decide (HF.evalH h x = y))).length : Int) =
      (HF.hashes.length : Int)
  pairwise : ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ →
    (HF.M : Int) * (HF.M : Int) *
      ((HF.hashes.filter (fun h => decide (HF.evalH h x₁ = y && HF.evalH h x₂ = y))).length : Int) =
      (HF.hashes.length : Int)

def indH {X Y H : Type} [DecidableEq Y] (HF : HashFamily X Y H) (y : Y) (h : H) (x : X) : Int :=
  if HF.evalH h x = y then 1 else 0

theorem bucketLoad_eq_sumInt {X Y H : Type} [DecidableEq Y]
    (HF : HashFamily X Y H) (S : List X) (y : Y) (h : H) :
    (bucketLoad HF S y h : Int) = sumInt S (indH HF y h) := by
  induction S with
  | nil => simp [bucketLoad, sumInt]
  | cons a as ih =>
    rw [sumInt_cons]
    simp only [bucketLoad, List.filter_cons, indH] at ih ⊢
    by_cases ha : HF.evalH h a = y
    · simp [ha, ih]; omega
    · simp [ha, ih]

theorem sumInt_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumInt xs (fun x => sumInt ys (f x)) = sumInt ys (fun y => sumInt xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [sumInt]
    induction ys with
    | nil => rfl
    | cons b bs _ =>
      have h0 : sumInt (b :: bs) (fun _ => (0 : Int)) = 0 := by rw [sumInt_const]; omega
      simpa [sumInt] using h0.symm
  | cons a as ih =>
    simp only [sumInt_cons, ih]
    rw [← sumInt_add]

theorem sumInt_indH_hashes {X Y H : Type} [DecidableEq Y]
    (HF : HashFamily X Y H) (y : Y) (x : X) :
    sumInt HF.hashes (fun h => indH HF y h x) =
      ((HF.hashes.filter (fun h => decide (HF.evalH h x = y))).length : Int) := by
  induction HF.hashes with
  | nil => simp [sumInt]
  | cons h hs ih =>
    rw [sumInt_cons, List.filter_cons]
    simp only [indH] at ih ⊢
    by_cases he : HF.evalH h x = y
    · simp [he, ih]; omega
    · simp [he, ih]

theorem sumInt_indH_pair_hashes {X Y H : Type} [DecidableEq Y]
    (HF : HashFamily X Y H) (y : Y) (x₁ x₂ : X) :
    sumInt HF.hashes (fun h => indH HF y h x₁ * indH HF y h x₂) =
      ((HF.hashes.filter (fun h => decide (HF.evalH h x₁ = y && HF.evalH h x₂ = y))).length : Int) := by
  induction HF.hashes with
  | nil => simp [sumInt]
  | cons h hs ih =>
    rw [sumInt_cons, List.filter_cons]
    simp only [indH] at ih ⊢
    by_cases h1 : HF.evalH h x₁ = y <;> by_cases h2 : HF.evalH h x₂ = y
    · simp [h1, h2, ih]; omega
    · simp [h1, h2, ih]
    · simp [h1, h2, ih]
    · simp [h1, h2, ih]

/-- **First Moment Identity (`stockmeyer_first_moment`)**:
    `M * ∑_{h ∈ H} Z(h) = |H| * |S|`. -/
theorem stockmeyer_first_moment {X Y H : Type} [DecidableEq Y]
    (HF : HashFamily X Y H) (S : List X) (y : Y) (hpair : IsPairwiseOn HF S y) :
    (HF.M : Int) * sumInt HF.hashes (fun h => (bucketLoad HF S y h : Int)) =
      (HF.hashes.length : Int) * (S.length : Int) := by
  have h1 : sumInt HF.hashes (fun h => (bucketLoad HF S y h : Int)) =
      sumInt S (fun x => sumInt HF.hashes (fun h => indH HF y h x)) := by
    calc sumInt HF.hashes (fun h => (bucketLoad HF S y h : Int))
        = sumInt HF.hashes (fun h => sumInt S (indH HF y h)) := by
          apply sumInt_ext; intro h _; exact bucketLoad_eq_sumInt HF S y h
      _ = sumInt S (fun x => sumInt HF.hashes (fun h => indH HF y h x)) :=
          sumInt_swap HF.hashes S (fun h x => indH HF y h x)
  rw [h1, ← sumInt_scale]
  have h2 : sumInt S (fun x => (HF.M : Int) * sumInt HF.hashes (fun h => indH HF y h x)) =
      sumInt S (fun _ => (HF.hashes.length : Int)) := by
    apply sumInt_ext; intro x hx
    rw [sumInt_indH_hashes]
    exact hpair.uniform x hx
  rw [h2, sumInt_const]
  exact Int.mul_comm _ _

/-- **Second Moment Identity (`stockmeyer_second_moment`)**:
    `M^2 * ∑_{h ∈ H} Z(h)^2 = |H| * (M * |S| + |S| * (|S| - 1))`. -/
theorem stockmeyer_second_moment {X Y H : Type} [DecidableEq X] [DecidableEq Y]
    (HF : HashFamily X Y H) (S : List X) (y : Y) (hpair : IsPairwiseOn HF S y) :
    (HF.M : Int) * (HF.M : Int) *
        sumInt HF.hashes (fun h => (bucketLoad HF S y h : Int) * (bucketLoad HF S y h : Int)) =
      (HF.hashes.length : Int) *
        ((HF.M : Int) * (S.length : Int) + (S.length : Int) * ((S.length : Int) - 1)) := by
  have hsq : ∀ h : H, (bucketLoad HF S y h : Int) * (bucketLoad HF S y h : Int) =
      sumInt S (fun x₁ => sumInt S (fun x₂ => indH HF y h x₁ * indH HF y h x₂)) := by
    intro h
    rw [bucketLoad_eq_sumInt]
    have hmul : ∀ (A : List X) (f g : X → Int),
        sumInt A f * sumInt S g = sumInt A (fun x₁ => sumInt S (fun x₂ => f x₁ * g x₂)) := by
      intro A f g
      induction A with
      | nil => simp [sumInt]
      | cons a as iha =>
        rw [sumInt_cons, Int.add_mul, iha, sumInt_cons, sumInt_scale]
    exact hmul S (indH HF y h) (indH HF y h)
  have hswap1 : sumInt HF.hashes (fun h => (bucketLoad HF S y h : Int) * (bucketLoad HF S y h : Int)) =
      sumInt S (fun x₁ => sumInt S (fun x₂ => sumInt HF.hashes (fun h => indH HF y h x₁ * indH HF y h x₂))) := by
    calc sumInt HF.hashes (fun h => (bucketLoad HF S y h : Int) * (bucketLoad HF S y h : Int))
        = sumInt HF.hashes (fun h => sumInt S (fun x₁ => sumInt S (fun x₂ => indH HF y h x₁ * indH HF y h x₂))) := by
          apply sumInt_ext; intro h _; exact hsq h
      _ = sumInt S (fun x₁ => sumInt HF.hashes (fun h => sumInt S (fun x₂ => indH HF y h x₁ * indH HF y h x₂))) :=
          sumInt_swap _ _ _
      _ = sumInt S (fun x₁ => sumInt S (fun x₂ => sumInt HF.hashes (fun h => indH HF y h x₁ * indH HF y h x₂))) := by
          apply sumInt_ext; intro x₁ _; exact sumInt_swap _ _ _
  rw [hswap1, ← sumInt_scale]
  have hinner : ∀ x₁ ∈ S,
      (HF.M : Int) * (HF.M : Int) *
        sumInt S (fun x₂ => sumInt HF.hashes (fun h => indH HF y h x₁ * indH HF y h x₂)) =
      (HF.hashes.length : Int) * ((HF.M : Int) + ((S.length : Int) - 1)) := by
    intro x₁ hx₁
    rw [← sumInt_scale]
    have hgen : ∀ (L : List X), L.Nodup →
        (∀ x₂ ∈ L, x₂ ≠ x₁ → (HF.M : Int) * (HF.M : Int) *
          sumInt HF.hashes (fun h => indH HF y h x₁ * indH HF y h x₂) = (HF.hashes.length : Int)) →
        sumInt L (fun x₂ => (HF.M : Int) * (HF.M : Int) *
          sumInt HF.hashes (fun h => indH HF y h x₁ * indH HF y h x₂)) =
        (HF.hashes.length : Int) * ((L.length : Int) + if x₁ ∈ L then (HF.M : Int) - 1 else 0) := by
      intro L hLnd hLpair
      induction L with
      | nil => simp [sumInt]
      | cons a as iha =>
        rw [sumInt_cons]
        have hnd_as := (List.nodup_cons.mp hLnd).2
        have hnot_as := (List.nodup_cons.mp hLnd).1
        have iha' := iha hnd_as (fun x hx => hLpair x (List.mem_cons_of_mem _ hx))
        by_cases ha : a = x₁
        · subst ha
          have hmem : a ∉ as := hnot_as
          have hdiag : (HF.M : Int) * (HF.M : Int) *
              sumInt HF.hashes (fun h => indH HF y h a * indH HF y h a) =
              (HF.M : Int) * (HF.hashes.length : Int) := by
            have hind : ∀ h ∈ HF.hashes, indH HF y h a * indH HF y h a = indH HF y h a := by
              intro h _; simp only [indH]; split <;> simp
            rw [sumInt_ext HF.hashes _ _ hind, sumInt_indH_hashes, Int.mul_assoc, hpair.uniform a hx₁]
          simp only [List.mem_cons, true_or, ↓reduceIte, hmem, List.length_cons] at iha' ⊢
          rw [hdiag, iha']
          have h1 : (HF.M : Int) * (HF.hashes.length : Int) + (HF.hashes.length : Int) * ((as.length : Int) + 0) =
              (HF.hashes.length : Int) * (((as.length : Int) + 1) + ((HF.M : Int) - 1)) := by
            rw [Int.add_zero, Int.mul_comm (HF.M : Int) (HF.hashes.length : Int), ← Int.mul_add]
            congr 1; omega
          exact h1
        · have hne : a ≠ x₁ := ha
          have hoff : (HF.M : Int) * (HF.M : Int) *
              sumInt HF.hashes (fun h => indH HF y h x₁ * indH HF y h a) = (HF.hashes.length : Int) :=
            hLpair a (List.mem_cons_self ..) hne
          have hmem_iff : (x₁ ∈ a :: as) ↔ (x₁ ∈ as) := by
            simp [List.mem_cons, Ne.symm hne]
          simp only [hmem_iff, List.length_cons, Int.natCast_add, Int.natCast_one]
          rw [hoff, iha']
          by_cases hmem : x₁ ∈ as
          · simp only [hmem, ↓reduceIte]
            simp only [Int.mul_add, Int.mul_one]; omega
          · simp only [hmem, ↓reduceIte, Int.add_zero]
            simp only [Int.mul_add, Int.mul_one]; omega
    have hres := hgen S hpair.nodup (fun x₂ hx₂ hne => by
      rw [sumInt_indH_pair_hashes]
      exact hpair.pairwise x₁ hx₁ x₂ hx₂ (Ne.symm hne))
    simp only [hx₁, ↓reduceIte] at hres
    rw [hres]
    congr 1; omega
  have houter : sumInt S (fun x₁ => (HF.M : Int) * (HF.M : Int) *
        sumInt S (fun x₂ => sumInt HF.hashes (fun h => indH HF y h x₁ * indH HF y h x₂))) =
      sumInt S (fun _ => (HF.hashes.length : Int) * ((HF.M : Int) + ((S.length : Int) - 1))) := by
    apply sumInt_ext; intro x₁ hx₁; exact hinner x₁ hx₁
  rw [houter, sumInt_const]
  rw [← Int.mul_assoc, Int.mul_comm (S.length : Int) (HF.hashes.length : Int), Int.mul_assoc]
  congr 1
  rw [Int.mul_add, Int.mul_comm (S.length : Int) (HF.M : Int)]

/-! ## Section 3: Chebyshev Variance Identity & Stockmeyer Approximation -/

/-- **Exact Chebyshev Variance Identity (`stockmeyer_variance_identity`)**:
    `∑_{h ∈ H} (M * Z(h) - |S|)^2 = |H| * |S| * (M - 1)`. -/
theorem stockmeyer_variance_identity {X Y H : Type} [DecidableEq X] [DecidableEq Y]
    (HF : HashFamily X Y H) (S : List X) (y : Y) (hpair : IsPairwiseOn HF S y) :
    sumInt HF.hashes (fun h =>
        ((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int)) *
        ((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int))) =
      (HF.hashes.length : Int) * (S.length : Int) * ((HF.M : Int) - 1) := by
  let M : Int := HF.M
  let s : Int := S.length
  let Hlen : Int := HF.hashes.length
  have hexp : sumInt HF.hashes (fun h =>
        (M * (bucketLoad HF S y h : Int) - s) * (M * (bucketLoad HF S y h : Int) - s)) =
      sumInt HF.hashes (fun h => M * M * ((bucketLoad HF S y h : Int) * (bucketLoad HF S y h : Int))) -
      sumInt HF.hashes (fun h => (2 * s) * (M * (bucketLoad HF S y h : Int))) +
      sumInt HF.hashes (fun _ => s * s) := by
    rw [← sumInt_sub, ← sumInt_add]
    apply sumInt_ext; intro h _
    let Z : Int := bucketLoad HF S y h
    have h1 : (M * Z - s) * (M * Z - s) = M * Z * (M * Z) - (2 * s) * (M * Z) + s * s := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h2 : s * (M * Z) + (M * Z) * s = (2 * s) * (M * Z) := by
        rw [Int.mul_comm (M * Z) s, ← Int.two_mul, Int.mul_assoc]
      omega
    have h2 : M * Z * (M * Z) = M * M * (Z * Z) := by
      calc M * Z * (M * Z) = M * (Z * (M * Z)) := by rw [Int.mul_assoc]
        _ = M * (M * Z * Z) := by rw [Int.mul_comm Z (M * Z), Int.mul_assoc]
        _ = M * M * (Z * Z) := by simp only [Int.mul_assoc]
    rw [h1, h2]
  rw [hexp]
  dsimp only [M]
  rw [sumInt_scale HF.hashes (↑HF.M * ↑HF.M), sumInt_scale HF.hashes (2 * s), sumInt_const]
  have hsum_m : (sumInt HF.hashes fun h => ↑HF.M * ↑(bucketLoad HF S y h)) =
      ↑HF.M * sumInt HF.hashes fun h => ↑(bucketLoad HF S y h) := sumInt_scale _ _ _
  rw [hsum_m, stockmeyer_second_moment HF S y hpair, stockmeyer_first_moment HF S y hpair]
  have hclean : Hlen * (M * s + s * (s - 1)) - (2 * s) * (Hlen * s) + Hlen * (s * s) =
      Hlen * s * (M - 1) := by
    have hss : s * (s - 1) = s * s - s := by rw [Int.mul_sub, Int.mul_one]
    have ha : Hlen * (M * s + s * (s - 1)) = Hlen * s * M + Hlen * (s * s) - Hlen * s := by
      rw [hss, Int.mul_add, Int.mul_sub, Int.mul_comm M s, ← Int.mul_assoc]; omega
    have hb : (2 * s) * (Hlen * s) = 2 * (Hlen * (s * s)) := by
      calc (2 * s) * (Hlen * s) = 2 * (s * (Hlen * s)) := by rw [Int.mul_assoc]
        _ = 2 * (Hlen * (s * s)) := by rw [Int.mul_comm s (Hlen * s), Int.mul_assoc, Int.mul_comm s s]
    rw [ha, hb, Int.mul_sub, Int.mul_one]; omega
  exact hclean

/-- **Stockmeyer's Multiplicative Approximation Theorem (`stockmeyer_chebyshev_approx`)**:
    For any precision `k ≥ 1`, if `4 * k^2 * M ≤ |S|` (with `|S| ≥ 1`), then the bad
    hashes where `|M * Z(h) - |S|| > |S| / k` (i.e. `k^2 * (M * Z(h) - |S|)^2 > |S|^2`)
    constitute at most `1/4` of `HF.hashes`:
    `4 * bad.length ≤ HF.hashes.length`, and every good hash satisfies
    `(k - 1) * |S| ≤ k * M * Z(h) ≤ (k + 1) * |S|`! -/
theorem stockmeyer_chebyshev_approx {X Y H : Type} [DecidableEq X] [DecidableEq Y]
    (HF : HashFamily X Y H) (S : List X) (y : Y) (hpair : IsPairwiseOn HF S y)
    (k : Nat) (_hk : 1 ≤ k) (hS : 1 ≤ S.length)
    (hthresh : 4 * k * k * HF.M ≤ S.length) :
    let bad := HF.hashes.filter (fun h =>
      decide ((S.length : Int) * (S.length : Int) <
        (k : Int) * (k : Int) *
          (((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int)) *
           ((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int)))))
    4 * bad.length ≤ HF.hashes.length ∧
    (∀ h ∈ HF.hashes, h ∉ bad →
      ((k : Int) - 1) * (S.length : Int) ≤ (k : Int) * (HF.M : Int) * (bucketLoad HF S y h : Int) ∧
      (k : Int) * (HF.M : Int) * (bucketLoad HF S y h : Int) ≤ ((k : Int) + 1) * (S.length : Int)) := by
  intro bad
  have hvar := stockmeyer_variance_identity HF S y hpair
  let f : H → Int := fun h =>
    (k : Int) * (k : Int) *
      (((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int)) *
       ((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int)))
  have hnn : ∀ h ∈ HF.hashes, 0 ≤ f h := by
    intro h _
    apply Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg k))
    have hsq_nn : ∀ a : Int, 0 ≤ a * a := fun a => by
      cases Int.le_total 0 a with
      | inl h => exact Int.mul_nonneg h h
      | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    exact hsq_nn _
  have hsum_ge : (bad.length : Int) * ((S.length : Int) * (S.length : Int)) ≤ sumInt HF.hashes f := by
    apply sumInt_ge_filter_mul
    · exact hnn
    · intro h _ hh
      simp only [decide_eq_true_eq] at hh
      exact Int.le_of_lt hh
  have hsum_eq : sumInt HF.hashes f =
      (k : Int) * (k : Int) * ((HF.hashes.length : Int) * (S.length : Int) * ((HF.M : Int) - 1)) := by
    simp only [f]
    rw [sumInt_scale, hvar]
  have hle_m : ((HF.M : Int) - 1) ≤ (HF.M : Int) := by omega
  have hbound_int : (bad.length : Int) * ((S.length : Int) * (S.length : Int)) ≤
      (k : Int) * (k : Int) * ((HF.hashes.length : Int) * (S.length : Int) * (HF.M : Int)) := by
    rw [hsum_eq] at hsum_ge
    refine Int.le_trans hsum_ge ?_
    apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg k))
    exact Int.mul_le_mul_of_nonneg_left hle_m (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have h4 : 4 * bad.length ≤ HF.hashes.length := by
    have hnat_int : ((bad.length * (S.length * S.length) : Nat) : Int) ≤
        ((k * k * (HF.hashes.length * S.length * HF.M) : Nat) : Int) := by
      simp only [Int.natCast_mul]
      exact hbound_int
    have hnat : bad.length * (S.length * S.length) ≤ k * k * (HF.hashes.length * S.length * HF.M) :=
      Int.ofNat_le.mp hnat_int
    have hmul : 4 * bad.length * (S.length * S.length) ≤ HF.hashes.length * (S.length * S.length) := by
      calc 4 * bad.length * (S.length * S.length)
          = 4 * (bad.length * (S.length * S.length)) := Nat.mul_assoc _ _ _
        _ ≤ 4 * (k * k * (HF.hashes.length * S.length * HF.M)) := Nat.mul_le_mul_left 4 hnat
        _ = HF.hashes.length * ((4 * k * k * HF.M) * S.length) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ HF.hashes.length * (S.length * S.length) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S.length hthresh)
    have hS2 : 0 < S.length * S.length := Nat.mul_pos hS hS
    exact Nat.le_of_mul_le_mul_right hmul hS2
  refine ⟨h4, fun h hh hnbad => ?_⟩
  have hle : (k : Int) * (k : Int) *
      (((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int)) *
       ((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int))) ≤
      (S.length : Int) * (S.length : Int) := by
    have hnot : ¬ (S.length : Int) * (S.length : Int) <
        (k : Int) * (k : Int) *
          (((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int)) *
           ((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int))) := by
      intro hlt
      exact hnbad (List.mem_filter.mpr ⟨hh, decide_eq_true hlt⟩)
    exact Int.not_lt.mp hnot
  -- Let `D = k * (M * Z(h) - S)`. Then `D^2 ≤ S^2` implies `-S ≤ D ≤ S`.
  let D : Int := (k : Int) * ((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int))
  have hD2 : D * D ≤ (S.length : Int) * (S.length : Int) := by
    have hmul : D * D = (k : Int) * (k : Int) *
        (((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int)) *
         ((HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int))) := by
      dsimp [D]
      let W : Int := (HF.M : Int) * (bucketLoad HF S y h : Int) - (S.length : Int)
      calc (k : Int) * W * ((k : Int) * W)
          = (k : Int) * (W * ((k : Int) * W)) := by rw [Int.mul_assoc]
        _ = (k : Int) * ((k : Int) * (W * W)) := by rw [Int.mul_left_comm W (k : Int) W]
        _ = (k : Int) * (k : Int) * (W * W) := by rw [Int.mul_assoc]
    rw [hmul]; exact hle
  have hbounds : -(S.length : Int) ≤ D ∧ D ≤ (S.length : Int) := by
    have hdiff : ((S.length : Int) - D) * ((S.length : Int) + D) ≥ 0 := by
      have h1 : ((S.length : Int) - D) * ((S.length : Int) + D) =
          (S.length : Int) * (S.length : Int) - D * D := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm D (S.length : Int)]; omega
      omega
    constructor
    · apply Int.not_lt.mp; intro hc
      have h1 : (S.length : Int) + D < 0 := by omega
      have h2 : (S.length : Int) - D > 0 := by omega
      have hneg := Int.mul_neg_of_pos_of_neg h2 h1
      omega
    · apply Int.not_lt.mp; intro hc
      have h1 : (S.length : Int) - D < 0 := by omega
      have h2 : (S.length : Int) + D > 0 := by omega
      have hneg := Int.mul_neg_of_neg_of_pos h1 h2
      omega
  have hD_eq : D = (k : Int) * (HF.M : Int) * (bucketLoad HF S y h : Int) - (k : Int) * (S.length : Int) := by
    dsimp [D]; rw [Int.mul_sub, Int.mul_assoc]
  have hlo : ((k : Int) - 1) * (S.length : Int) = (k : Int) * (S.length : Int) - (S.length : Int) := by
    rw [Int.sub_mul, Int.one_mul]
  have hhi : ((k : Int) + 1) * (S.length : Int) = (k : Int) * (S.length : Int) + (S.length : Int) := by
    rw [Int.add_mul, Int.one_mul]
  omega

end ComplexityTheory.StockmeyerCounting

#print axioms ComplexityTheory.StockmeyerCounting.stockmeyer_first_moment
#print axioms ComplexityTheory.StockmeyerCounting.stockmeyer_second_moment
#print axioms ComplexityTheory.StockmeyerCounting.stockmeyer_variance_identity
#print axioms ComplexityTheory.StockmeyerCounting.stockmeyer_chebyshev_approx
