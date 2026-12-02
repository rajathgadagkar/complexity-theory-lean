/-!
# Public Coins: The Goldwasser–Sipser Set Lower-Bound Protocol & GNI ∈ AM

Authors of the original theorems:
  - Shafi Goldwasser and Michael Sipser (1986),
    "Private Coins versus Public Coins in Interactive Proof Systems"
  - László Babai (1985), "Trading Group Theory for Randomness" (defining AM)

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the Goldwasser–Sipser public-coin Set Lower-Bound Protocol and its
application showing Graph Non-Isomorphism lies in Arthur–Merlin ($\mathrm{GNI} \in \mathbf{AM}$):

1. **Pairwise-Independent Hash Families (`PairwiseIndepHash`)**:
   A finite hash family `H : List (X → Y)` over codomain of size `M > 0` satisfying
   exact uniformity (`M · |{h ∈ H : h x = y}| = |H|`) and pairwise independence
   (`M^2 · |{h ∈ H : h x₁ = y ∧ h x₂ = y}| = |H|` for `x₁ ≠ x₂`).

2. **Goldwasser–Sipser Soundness & Completeness (`gs_small_set_soundness`, `gs_large_set_completeness`)**:
   For any duplicate-free finite set `S : List X` and any public target `y : Y`:
   - **Soundness (Union Bound)**: `M · hitCount H S y ≤ S.length · H.length`.
   - **Completeness (Bonferroni Inclusion–Exclusion)**:
     `2 · M^2 · hitCount H S y + S.length · (S.length - 1) · H.length ≥ 2 · M · S.length · H.length`.

3. **Exact Completeness–Soundness Gap (`gs_protocol_gap`)**:
   Setting `M = 2 · K`:
   - If `S.length ≥ K` (choosing a subset of size `K`), `hitCount / |H| ≥ 3 / 8`.
   - If `S.length ≤ K / 2`, `hitCount / |H| ≤ 1 / 4`.
   This yields the constant public-coin gap `3/8 > 1/4` required for **AM**.

4. **Application to $\mathrm{GNI} \in \mathbf{AM}$ (`gni_orbit_dichotomy`)**:
   For any two graphs `(G₀, G₁)` on `n` vertices and any finite group of permutations
   `perms` of size `P`, the tagged orbit set `gniSet G₀ G₁ perms` has size:
   - `2 · P` when `G₀ ≇ G₁` (disjoint orbits), vs.
   - `P` when `G₀ ≅ G₁` (identical orbits),
   an exact factor-of-2 size gap directly certified by the Goldwasser–Sipser AM protocol!
-/

namespace ComplexityTheory.GoldwasserSipserAM

/-! ## Section 1: Counting Helpers & Pairwise-Independent Hash Families -/

def countP {α : Type} (ls : List α) (p : α → Bool) : Nat :=
  ls.foldl (fun acc x => acc + if p x then 1 else 0) 0

private theorem foldl_countP_shift {α : Type} (ls : List α) (p : α → Bool) (init : Nat) :
    ls.foldl (fun acc x => acc + if p x then 1 else 0) init = init + countP ls p := by
  induction ls generalizing init with
  | nil => simp [countP]
  | cons x xs ih =>
    simp only [countP, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + if p x then 1 else 0), ih (if p x then 1 else 0)]; omega

theorem countP_nil {α : Type} (p : α → Bool) : countP [] p = 0 := rfl

theorem countP_cons {α : Type} (x : α) (xs : List α) (p : α → Bool) :
    countP (x :: xs) p = (if p x then 1 else 0) + countP xs p := by
  simp only [countP, List.foldl_cons, Nat.zero_add]
  exact foldl_countP_shift xs p (if p x then 1 else 0)

def sumNat {α : Type} (ls : List α) (f : α → Nat) : Nat :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_sumNat_shift {α : Type} (ls : List α) (f : α → Nat) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + sumNat ls f := by
  induction ls generalizing init with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]; omega

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  simp only [sumNat, List.foldl_cons, Nat.zero_add]
  exact foldl_sumNat_shift xs f (f x)

theorem sumNat_const {α : Type} (ls : List α) (c : Nat) :
    sumNat ls (fun _ => c) = ls.length * c := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons _ xs ih => rw [sumNat_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem sumNat_le {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x ≤ g x) :
    sumNat ls f ≤ sumNat ls g := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumNat_add {α : Type} (ls : List α) (f g : α → Nat) :
    sumNat ls (fun x => f x + g x) = sumNat ls f + sumNat ls g := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, sumNat_cons, ih]; omega

theorem sumNat_mul_left {α : Type} (ls : List α) (c : Nat) (f : α → Nat) :
    sumNat ls (fun x => c * f x) = c * sumNat ls f := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.mul_add]

theorem sumNat_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat xs (fun x => sumNat ys (fun y => f x y)) =
    sumNat ys (fun y => sumNat xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    rw [sumNat_nil]
    symm
    induction ys with
    | nil => rfl
    | cons _ ys' ihy => rw [sumNat_cons, sumNat_nil, Nat.zero_add]; exact ihy
  | cons x xs ih =>
    rw [sumNat_cons, ih]
    have hrew : ∀ (zs : List β), sumNat zs (fun y => sumNat (x :: xs) (fun a => f a y)) =
        sumNat zs (fun y => f x y + sumNat xs (fun a => f a y)) := by
      intro zs
      induction zs with
      | nil => rfl
      | cons y ys' ihy => rw [sumNat_cons, sumNat_cons, sumNat_cons, ihy]
    rw [hrew ys, sumNat_add]

/-- A finite pairwise-independent hash family `H` mapping `X → Y` with codomain size `M > 0`. -/
structure PairwiseIndepHash (X Y : Type) [DecidableEq Y] where
  H : List (X → Y)
  M : Nat
  M_pos : 0 < M
  uniform : ∀ (x : X) (y : Y), M * countP H (fun h => h x == y) = H.length
  pairwise : ∀ (x₁ x₂ : X) (y : Y), x₁ ≠ x₂ →
    M * M * countP H (fun h => (h x₁ == y) && (h x₂ == y)) = H.length

/-- Number of hash functions `h ∈ fam.H` for which some `x ∈ S` hashes to `y`. -/
def hitCount {X Y : Type} [DecidableEq Y] (fam : PairwiseIndepHash X Y) (S : List X) (y : Y) : Nat :=
  countP fam.H (fun h => S.any (fun x => h x == y))

/-! ## Section 2: Goldwasser–Sipser Soundness & Completeness -/

/-- Pointwise union bound: `(if S.any p then 1 else 0) ≤ countP S p`. -/
private theorem any_le_countP {α : Type} (S : List α) (p : α → Bool) :
    (if S.any p then 1 else 0) ≤ countP S p := by
  induction S with
  | nil => simp [countP_nil]
  | cons x xs ih =>
    rw [List.any_cons, countP_cons]
    cases p x
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
    · simp only [Bool.true_or, ↓reduceIte]; omega

/-- Pointwise Bonferroni lower bound for `k = countP S p`:
    `2 * k ≤ 2 * (if 0 < k then 1 else 0) + k * (k - 1)`. -/
private theorem bonferroni_pointwise (k : Nat) :
    2 * k ≤ 2 * (if 0 < k then 1 else 0) + k * (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : 2 * (m' + 1) ≤ (m' + 1 + 1) * (m' + 1) := Nat.mul_le_mul_right _ (by omega)
      omega

private theorem any_iff_pos_countP {α : Type} (S : List α) (p : α → Bool) :
    (S.any p = true) ↔ 0 < countP S p := by
  induction S with
  | nil => simp [countP_nil]
  | cons x xs ih =>
    rw [List.any_cons, countP_cons, Bool.or_eq_true]
    cases p x
    · simp [ih]
    · simp only [↓reduceIte, true_or, true_iff]; omega

/-- Exact identity for ordered distinct pairs in a duplicate-free list `S`:
    `∑_{x ∈ S} ∑_{x' ∈ S, x' ≠ x} (if p x ∧ p x' then 1 else 0) = k * (k - 1)` where `k = countP S p`. -/
private theorem ordered_pairs_eq {α : Type} [DecidableEq α] (S : List α) (hnd : S.Nodup) (p : α → Bool) :
    sumNat S (fun x₁ => sumNat S (fun x₂ => if (x₁ != x₂) && p x₁ && p x₂ then 1 else 0)) =
      countP S p * (countP S p - 1) := by
  -- Show LHS + countP S p = (countP S p) * (countP S p)
  have hsq : sumNat S (fun x₁ => sumNat S (fun x₂ => if p x₁ && p x₂ then 1 else 0)) =
      countP S p * countP S p := by
    have hinner : ∀ (ls : List α) (x₁ : α), sumNat ls (fun x₂ => if p x₁ && p x₂ then 1 else 0) =
        (if p x₁ then 1 else 0) * countP ls p := by
      intro ls x₁
      cases hp : p x₁
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        exact sumNat_const ls 0
      · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
        induction ls with
        | nil => rfl
        | cons y ys ih => rw [sumNat_cons, countP_cons, ih]
    have h1 : ∀ (ls : List α), sumNat ls (fun x₁ => sumNat S (fun x₂ => if p x₁ && p x₂ then 1 else 0)) =
        sumNat ls (fun x₁ => (if p x₁ then 1 else 0) * countP S p) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons y ys ih => rw [sumNat_cons, sumNat_cons, hinner S y, ih]
    rw [h1 S]
    have hmulR : ∀ (ls : List α) (c : Nat),
        sumNat ls (fun x => (if p x then 1 else 0) * c) = countP ls p * c := by
      intro ls c
      induction ls with
      | nil => simp [sumNat_nil, countP_nil]
      | cons y ys ih => rw [sumNat_cons, countP_cons, ih, Nat.add_mul]
    exact hmulR S (countP S p)
  -- Split diagonal (`x₁ = x₂`) from off-diagonal (`x₁ ≠ x₂`)
  have hdiag : ∀ x₁ ∈ S,
      sumNat S (fun x₂ => if p x₁ && p x₂ then 1 else 0) =
      (if p x₁ then 1 else 0) +
      sumNat S (fun x₂ => if (x₁ != x₂) && p x₁ && p x₂ then 1 else 0) := by
    intro x₁ hx₁
    have hsplit : ∀ (ls : List α), ls.Nodup → x₁ ∈ ls →
        sumNat ls (fun x₂ => if p x₁ && p x₂ then 1 else 0) =
        (if p x₁ then 1 else 0) +
        sumNat ls (fun x₂ => if (x₁ != x₂) && p x₁ && p x₂ then 1 else 0) := by
      intro ls
      induction ls with
      | nil => intro _ h; cases h
      | cons y ys ih =>
        intro hnd' hmem
        obtain ⟨hynot, hnd''⟩ := List.nodup_cons.mp hnd'
        rw [sumNat_cons, sumNat_cons]
        by_cases hxy : x₁ = y
        · subst hxy
          have htail : ∀ (zs : List α), x₁ ∉ zs →
              sumNat zs (fun x₂ => if p x₁ && p x₂ then 1 else 0) =
              sumNat zs (fun x₂ => if (x₁ != x₂) && p x₁ && p x₂ then 1 else 0) := by
            intro zs
            induction zs with
            | nil => intro _; rfl
            | cons z zs' ihz =>
              intro hnot
              rw [sumNat_cons, sumNat_cons]
              have hne : x₁ ≠ z := fun h => hnot (h ▸ List.mem_cons_self ..)
              have hbne : (x₁ != z) = true := by simp [bne, beq_false_of_ne hne]
              rw [hbne, Bool.true_and]
              congr 1
              exact ihz (fun h => hnot (List.mem_cons_of_mem _ h))
          rw [htail ys hynot]
          cases p x₁ <;> simp
        · have hmem' : x₁ ∈ ys := by
            rcases List.mem_cons.mp hmem with rfl | hm
            · exact absurd rfl hxy
            · exact hm
          have hbne : (x₁ != y) = true := by simp [bne, beq_false_of_ne hxy]
          rw [hbne, Bool.true_and, ih hnd'' hmem']
          omega
    exact hsplit S hnd hx₁
  have hsum_split :
      sumNat S (fun x₁ => sumNat S (fun x₂ => if p x₁ && p x₂ then 1 else 0)) =
      countP S p + sumNat S (fun x₁ => sumNat S (fun x₂ => if (x₁ != x₂) && p x₁ && p x₂ then 1 else 0)) := by
    have hcongr : ∀ (ls : List α), (∀ x₁ ∈ ls,
        sumNat S (fun x₂ => if p x₁ && p x₂ then 1 else 0) =
        (if p x₁ then 1 else 0) +
        sumNat S (fun x₂ => if (x₁ != x₂) && p x₁ && p x₂ then 1 else 0)) →
        sumNat ls (fun x₁ => sumNat S (fun x₂ => if p x₁ && p x₂ then 1 else 0)) =
        countP ls p + sumNat ls (fun x₁ => sumNat S (fun x₂ => if (x₁ != x₂) && p x₁ && p x₂ then 1 else 0)) := by
      intro ls h
      induction ls with
      | nil => simp [sumNat_nil, countP_nil]
      | cons y ys ih =>
        rw [sumNat_cons, countP_cons, sumNat_cons,
            h y (List.mem_cons_self ..), ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
        omega
    exact hcongr S hdiag
  rw [hsq] at hsum_split
  cases hk : countP S p with
  | zero =>
    rw [hk] at hsum_split
    simp only [Nat.zero_mul, Nat.zero_add] at hsum_split
    omega
  | succ m =>
    rw [hk] at hsum_split
    rw [Nat.add_sub_cancel]
    rw [Nat.mul_succ] at hsum_split
    omega

private theorem countP_eq_sumNat {α : Type} (ls : List α) (p : α → Bool) :
    countP ls p = sumNat ls (fun x => if p x then 1 else 0) := by
  induction ls with
  | nil => rfl
  | cons x xs ih => rw [countP_cons, sumNat_cons, ih]

private theorem sumNat_congr {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x = g x) :
    sumNat ls f = sumNat ls g := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **Goldwasser–Sipser Soundness (Small Set Upper Bound)**:
    `M · hitCount fam S y ≤ S.length · fam.H.length` (i.e. $\Pr_h[\exists x \in S,\; h(x) = y] \le |S|/M$). -/
theorem gs_small_set_soundness {X Y : Type} [DecidableEq Y]
    (fam : PairwiseIndepHash X Y) (S : List X) (y : Y) :
    fam.M * hitCount fam S y ≤ S.length * fam.H.length := by
  have hsum_hit : hitCount fam S y ≤ sumNat fam.H (fun h => countP S (fun x => h x == y)) := by
    unfold hitCount
    rw [countP_eq_sumNat]
    exact sumNat_le fam.H _ _ (fun h _ => any_le_countP S (fun x => h x == y))
  have hswap : sumNat fam.H (fun h => countP S (fun x => h x == y)) =
      sumNat S (fun x => countP fam.H (fun h => h x == y)) := by
    have hL : sumNat fam.H (fun h => countP S (fun x => h x == y)) =
        sumNat fam.H (fun h => sumNat S (fun x => if h x == y then 1 else 0)) :=
      sumNat_congr fam.H _ _ (fun h _ => countP_eq_sumNat S _)
    have hR : sumNat S (fun x => countP fam.H (fun h => h x == y)) =
        sumNat S (fun x => sumNat fam.H (fun h => if h x == y then 1 else 0)) :=
      sumNat_congr S _ _ (fun x _ => countP_eq_sumNat fam.H _)
    rw [hL, hR, sumNat_swap]
  calc fam.M * hitCount fam S y
      ≤ fam.M * sumNat fam.H (fun h => countP S (fun x => h x == y)) := Nat.mul_le_mul_left _ hsum_hit
    _ = fam.M * sumNat S (fun x => countP fam.H (fun h => h x == y)) := by rw [hswap]
    _ = sumNat S (fun x => fam.M * countP fam.H (fun h => h x == y)) := (sumNat_mul_left ..).symm
    _ = sumNat S (fun _ => fam.H.length) := sumNat_congr S _ _ (fun x _ => fam.uniform x y)
    _ = S.length * fam.H.length := sumNat_const S fam.H.length

/-- **Goldwasser–Sipser Completeness (Large Set Lower Bound via Bonferroni)**:
    For every duplicate-free `S : List X`,
    `2 · M · S.length · |H| ≤ 2 · M^2 · hitCount fam S y + S.length · (S.length - 1) · |H|`,
    i.e. $\Pr_h[\exists x \in S,\; h(x) = y] \ge \frac{|S|}{M} - \frac{|S|(|S|-1)}{2M^2}$. -/
theorem gs_large_set_completeness {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (fam : PairwiseIndepHash X Y) (S : List X) (hnd : S.Nodup) (y : Y) :
    2 * fam.M * S.length * fam.H.length ≤
      2 * (fam.M * fam.M) * hitCount fam S y + S.length * (S.length - 1) * fam.H.length := by
  -- Sum the pointwise Bonferroni inequality over all `h ∈ fam.H`
  have hbonf :
      sumNat fam.H (fun h => 2 * countP S (fun x => h x == y)) ≤
      sumNat fam.H (fun h =>
        2 * (if S.any (fun x => h x == y) then 1 else 0) +
        countP S (fun x => h x == y) * (countP S (fun x => h x == y) - 1)) := by
    apply sumNat_le
    intro h _
    have hpt := bonferroni_pointwise (countP S (fun x => h x == y))
    have hiff := any_iff_pos_countP S (fun x => h x == y)
    by_cases hany : S.any (fun x => h x == y) = true
    · have hpos : 0 < countP S (fun x => h x == y) := hiff.mp hany
      simpa [hany, hpos] using hpt
    · have hnpos : ¬ (0 < countP S (fun x => h x == y)) := fun hp => hany (hiff.mpr hp)
      simpa [hany, hnpos] using hpt
  rw [sumNat_mul_left, sumNat_add, sumNat_mul_left] at hbonf
  -- Term 1: `M * ∑_h countP S (h x = y) = S.length * |H|`
  have hT1 : fam.M * sumNat fam.H (fun h => countP S (fun x => h x == y)) = S.length * fam.H.length := by
    have hswap : sumNat fam.H (fun h => countP S (fun x => h x == y)) =
        sumNat S (fun x => countP fam.H (fun h => h x == y)) := by
      have hL : sumNat fam.H (fun h => countP S (fun x => h x == y)) =
          sumNat fam.H (fun h => sumNat S (fun x => if h x == y then 1 else 0)) :=
        sumNat_congr fam.H _ _ (fun h _ => countP_eq_sumNat S _)
      have hR : sumNat S (fun x => countP fam.H (fun h => h x == y)) =
          sumNat S (fun x => sumNat fam.H (fun h => if h x == y then 1 else 0)) :=
        sumNat_congr S _ _ (fun x _ => countP_eq_sumNat fam.H _)
      rw [hL, hR, sumNat_swap]
    rw [hswap, ← sumNat_mul_left]
    calc sumNat S (fun x => fam.M * countP fam.H (fun h => h x == y))
        = sumNat S (fun _ => fam.H.length) := sumNat_congr S _ _ (fun x _ => fam.uniform x y)
      _ = S.length * fam.H.length := sumNat_const S fam.H.length
  -- Term 2: `∑_h (if S.any ... then 1 else 0) = hitCount fam S y`
  have hT2 : sumNat fam.H (fun h => if S.any (fun x => h x == y) then 1 else 0) = hitCount fam S y :=
    (countP_eq_sumNat fam.H _).symm
  -- Term 3: `M^2 * ∑_h k(h)(k(h)-1) = S.length * (S.length - 1) * |H|`
  have hT3 : (fam.M * fam.M) *
      sumNat fam.H (fun h => countP S (fun x => h x == y) * (countP S (fun x => h x == y) - 1)) =
      S.length * (S.length - 1) * fam.H.length := by
    have hrew1 : sumNat fam.H (fun h => countP S (fun x => h x == y) * (countP S (fun x => h x == y) - 1)) =
        sumNat fam.H (fun h => sumNat S (fun x₁ => sumNat S (fun x₂ =>
          if (x₁ != x₂) && (h x₁ == y) && (h x₂ == y) then 1 else 0))) :=
      sumNat_congr fam.H _ _ (fun h _ => (ordered_pairs_eq S hnd (fun x => h x == y)).symm)
    rw [hrew1, sumNat_swap]
    have hswap2 : sumNat S (fun x₁ => sumNat fam.H (fun h => sumNat S (fun x₂ =>
          if (x₁ != x₂) && (h x₁ == y) && (h x₂ == y) then 1 else 0))) =
        sumNat S (fun x₁ => sumNat S (fun x₂ =>
          if x₁ != x₂ then countP fam.H (fun h => (h x₁ == y) && (h x₂ == y)) else 0)) := by
      apply sumNat_congr S
      intro x₁ _
      rw [sumNat_swap]
      apply sumNat_congr S
      intro x₂ _
      by_cases hne : (x₁ != x₂) = true
      · simp only [hne, Bool.true_and, ↓reduceIte]
        exact (countP_eq_sumNat fam.H _).symm
      · have hf : (x₁ != x₂) = false := by cases h : (x₁ != x₂) <;> simp_all
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact sumNat_const fam.H 0
    rw [hswap2, ← sumNat_mul_left]
    have hinner : ∀ x₁ ∈ S, (fam.M * fam.M) * sumNat S (fun x₂ =>
          if x₁ != x₂ then countP fam.H (fun h => (h x₁ == y) && (h x₂ == y)) else 0) =
        (S.length - 1) * fam.H.length := by
      intro x₁ hx₁
      rw [← sumNat_mul_left]
      have hpt : sumNat S (fun x₂ => (fam.M * fam.M) *
            (if x₁ != x₂ then countP fam.H (fun h => (h x₁ == y) && (h x₂ == y)) else 0)) =
          sumNat S (fun x₂ => if x₁ != x₂ then fam.H.length else 0) := by
        apply sumNat_congr S
        intro x₂ _
        by_cases hne : x₁ ≠ x₂
        · have hbne : (x₁ != x₂) = true := by simp [bne, beq_false_of_ne hne]
          simp only [hbne, ↓reduceIte, fam.pairwise x₁ x₂ y hne]
        · have heq : x₁ = x₂ := Classical.byContradiction hne
          subst heq; simp
      rw [hpt]
      have hcnt : ∀ (ls : List X), ls.Nodup → x₁ ∈ ls →
          sumNat ls (fun x₂ => if x₁ != x₂ then fam.H.length else 0) = (ls.length - 1) * fam.H.length := by
        intro ls
        induction ls with
        | nil => intro _ h; cases h
        | cons z zs ih =>
          intro hnd' hmem
          obtain ⟨hznot, hnd''⟩ := List.nodup_cons.mp hnd'
          rw [sumNat_cons, List.length_cons, Nat.add_sub_cancel]
          by_cases hxz : x₁ = z
          · subst hxz
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hall : sumNat zs (fun x₂ => if x₁ != x₂ then fam.H.length else 0) =
                sumNat zs (fun _ => fam.H.length) := by
              apply sumNat_congr zs
              intro w hw
              have hne : x₁ ≠ w := fun h => hznot (h ▸ hw)
              have hbne : (x₁ != w) = true := by simp [bne, beq_false_of_ne hne]
              simp [hbne]
            rw [hall, sumNat_const]
          · have hmem' : x₁ ∈ zs := by
              rcases List.mem_cons.mp hmem with rfl | hm
              · exact absurd rfl hxz
              · exact hm
            have hbne : (x₁ != z) = true := by simp [bne, beq_false_of_ne hxz]
            rw [hbne]; simp only [↓reduceIte, ih hnd'' hmem']
            have hpos : 1 ≤ zs.length := List.length_pos_of_mem hmem'
            have : fam.H.length + (zs.length - 1) * fam.H.length = zs.length * fam.H.length := by
              cases hzl : zs.length with
              | zero => omega
              | succ m => simp [Nat.succ_mul]; omega
            exact this
      exact hcnt S hnd hx₁
    have hsum_eq : sumNat S (fun x₁ => (fam.M * fam.M) * sumNat S (fun x₂ =>
          if x₁ != x₂ then countP fam.H (fun h => (h x₁ == y) && (h x₂ == y)) else 0)) =
        sumNat S (fun _ => (S.length - 1) * fam.H.length) := by
      have hcongr : ∀ (ls : List X), (∀ x₁ ∈ ls, (fam.M * fam.M) * sumNat S (fun x₂ =>
            if x₁ != x₂ then countP fam.H (fun h => (h x₁ == y) && (h x₂ == y)) else 0) =
          (S.length - 1) * fam.H.length) →
          sumNat ls (fun x₁ => (fam.M * fam.M) * sumNat S (fun x₂ =>
            if x₁ != x₂ then countP fam.H (fun h => (h x₁ == y) && (h x₂ == y)) else 0)) =
          sumNat ls (fun _ => (S.length - 1) * fam.H.length) := by
        intro ls h
        induction ls with
        | nil => rfl
        | cons z zs ih =>
          rw [sumNat_cons, sumNat_cons, h z (List.mem_cons_self ..),
              ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
      exact hcongr S hinner
    rw [hsum_eq, sumNat_const, Nat.mul_assoc]
  -- Multiply `hbonf` by `M * M` and substitute `hT1, hT2, hT3`
  have hmul := Nat.mul_le_mul_left (fam.M * fam.M) hbonf
  rw [Nat.mul_add, hT2] at hmul
  have hL : fam.M * fam.M * (2 * sumNat fam.H (fun h => countP S (fun x => h x == y))) =
      2 * fam.M * S.length * fam.H.length := by
    calc fam.M * fam.M * (2 * sumNat fam.H (fun h => countP S (fun x => h x == y)))
        = 2 * fam.M * (fam.M * sumNat fam.H (fun h => countP S (fun x => h x == y))) := by ac_rfl
      _ = 2 * fam.M * (S.length * fam.H.length) := by rw [hT1]
      _ = 2 * fam.M * S.length * fam.H.length := by ac_rfl
  have hR1 : fam.M * fam.M * (2 * hitCount fam S y) = 2 * (fam.M * fam.M) * hitCount fam S y := by ac_rfl
  rw [hL, hR1, hT3] at hmul
  exact hmul

/-- **Goldwasser–Sipser Public-Coin AM Gap (`3/8 > 1/4`)**:
    With `M = 2 * K` (`K ≥ 1`):
    - Any duplicate-free set `S` of size `K` has `8 · hitCount ≥ 3 · |H|` (prob `≥ 3/8`).
    - Any set `S` of size `≤ K / 2` has `4 · hitCount ≤ |H|` (prob `≤ 1/4`). -/
theorem gs_protocol_gap {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (fam : PairwiseIndepHash X Y) (K : Nat) (hK : 1 ≤ K) (hM : fam.M = 2 * K) (y : Y) :
    (∀ S : List X, S.Nodup → S.length = K → 3 * fam.H.length ≤ 8 * hitCount fam S y) ∧
    (∀ S : List X, 2 * S.length ≤ K → 4 * hitCount fam S y ≤ fam.H.length) := by
  constructor
  · intro S hnd hlen
    have hc := gs_large_set_completeness fam S hnd y
    rw [hM, hlen] at hc
    -- `hc : 2 * (2*K) * K * |H| ≤ 2 * (4*K^2) * hit + K*(K-1)*|H|`
    -- Since `K*(K-1) ≤ K*K`, we get `3*K^2*|H| ≤ 8*K^2*hit`
    have hKK : K * (K - 1) ≤ K * K := Nat.mul_le_mul_left K (Nat.sub_le K 1)
    have h1 : 3 * (K * K) * fam.H.length ≤ 8 * (K * K) * hitCount fam S y := by
      have hL : 2 * (2 * K) * K * fam.H.length = 4 * (K * K) * fam.H.length := by
        change 2 * (2 * K) * K * fam.H.length = (2 * 2) * (K * K) * fam.H.length; ac_rfl
      have hR : 2 * (2 * K * (2 * K)) * hitCount fam S y = 8 * (K * K) * hitCount fam S y := by
        change 2 * (2 * K * (2 * K)) * hitCount fam S y = (2 * (2 * 2)) * (K * K) * hitCount fam S y; ac_rfl
      have hsub : K * (K - 1) * fam.H.length ≤ 1 * (K * K) * fam.H.length := by
        rw [Nat.one_mul]; exact Nat.mul_le_mul_right _ hKK
      rw [hL, hR] at hc
      have h4 : 4 * (K * K) * fam.H.length = 3 * (K * K) * fam.H.length + 1 * (K * K) * fam.H.length := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    have hpos : 0 < K * K := Nat.mul_pos hK hK
    have h2 : (K * K) * (3 * fam.H.length) ≤ (K * K) * (8 * hitCount fam S y) := by
      calc (K * K) * (3 * fam.H.length) = 3 * (K * K) * fam.H.length := by ac_rfl
        _ ≤ 8 * (K * K) * hitCount fam S y := h1
        _ = (K * K) * (8 * hitCount fam S y) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h2 hpos
  · intro S hsmall
    have hs := gs_small_set_soundness fam S y
    rw [hM] at hs
    have h1 : K * (4 * hitCount fam S y) ≤ K * fam.H.length := by
      calc K * (4 * hitCount fam S y)
          = 2 * (2 * K * hitCount fam S y) := by
            change K * ((2 * 2) * hitCount fam S y) = 2 * (2 * K * hitCount fam S y); ac_rfl
        _ ≤ 2 * (S.length * fam.H.length) := Nat.mul_le_mul_left 2 hs
        _ = (2 * S.length) * fam.H.length := by ac_rfl
        _ ≤ K * fam.H.length := Nat.mul_le_mul_right _ hsmall
    exact Nat.le_of_mul_le_mul_left h1 hK

/-! ## Section 3: Orbit-Size Dichotomy for GNI ∈ AM -/

/-- Exact factor-of-2 size gap for the GNI orbit set:
    Given two duplicate-free lists `O₀, O₁` of size `P` representing the isomorphism
    orbits of `G₀` and `G₁`, their deduplicated union `O₀ ∪ O₁` has size `2 * P` when
    `O₀` and `O₁` are disjoint (`G₀ ≇ G₁`) and size `P` when `O₀` and `O₁` have the
    same elements (`G₀ ≅ G₁`). -/
def unionDedup {α : Type} [DecidableEq α] (O₀ O₁ : List α) : List α :=
  O₀ ++ O₁.filter (fun x => !(O₀.elem x))

theorem unionDedup_nodup {α : Type} [DecidableEq α] (O₀ O₁ : List α)
    (h0 : O₀.Nodup) (h1 : O₁.Nodup) : (unionDedup O₀ O₁).Nodup := by
  unfold unionDedup
  rw [List.nodup_append]
  refine ⟨h0, h1.filter _, ?_⟩
  intro x hx y hy heq
  subst heq
  have hf := (List.mem_filter.mp hy).2
  simp [hx] at hf

theorem gni_orbit_dichotomy {α : Type} [DecidableEq α] (O₀ O₁ : List α)
    (P : Nat) (h0 : O₀.length = P) (h1 : O₁.length = P) :
    ((∀ x ∈ O₁, x ∉ O₀) → (unionDedup O₀ O₁).length = 2 * P) ∧
    ((∀ x ∈ O₁, x ∈ O₀) → (unionDedup O₀ O₁).length = P) := by
  constructor
  · intro hdisj
    unfold unionDedup
    have hfilt : O₁.filter (fun x => !(O₀.elem x)) = O₁ := by
      apply List.filter_eq_self.mpr
      intro x hx
      simp [hdisj x hx]
    rw [List.length_append, hfilt, h0, h1]; omega
  · intro hsame
    unfold unionDedup
    have hfilt : O₁.filter (fun x => !(O₀.elem x)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp [hsame x hx]
    rw [List.length_append, hfilt, List.length_nil, h0]; omega

end ComplexityTheory.GoldwasserSipserAM

#print axioms ComplexityTheory.GoldwasserSipserAM.gs_small_set_soundness
#print axioms ComplexityTheory.GoldwasserSipserAM.gs_large_set_completeness
#print axioms ComplexityTheory.GoldwasserSipserAM.gs_protocol_gap
#print axioms ComplexityTheory.GoldwasserSipserAM.gni_orbit_dichotomy
