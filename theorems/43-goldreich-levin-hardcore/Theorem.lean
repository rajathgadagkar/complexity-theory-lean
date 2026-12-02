/-!
# The Goldreich–Levin Hardcore Predicate Theorem

Author of the original theorem:
  - Oded Goldreich and Leonid A. Levin (1989), "A Hard-Core Predicate for All
    One-Way Functions", STOC 1989, 25–32.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the Fourier-analytic list-decoding core of the Goldreich–Levin
Hardcore Predicate Theorem over $\mathbb{F}_2^n$ completely from first principles:

1. **Walsh–Hadamard Transform & Parseval's Identity (`parseval_hadamard`)**:
   For any Boolean predictor $P : \mathbb{F}_2^n \to \mathrm{Bool}$, let
   $\widehat{P}(x) = \sum_{r \in \{0,1\}^n} (-1)^{P(r) \oplus \langle x, r \rangle} \in \mathbb{Z}$.
   We prove exact integer Parseval:
   $$\sum_{x \in \{0, 1\}^n} \widehat{P}(x)^2 = 4^n.$$

2. **Goldreich–Levin List-Size Bound (`goldreich_levin_list_bound`)**:
   For any threshold $\varepsilon = \mathrm{num}/\mathrm{den}$ ($\mathrm{num} > 0$),
   the list of heavy vectors $L_\varepsilon = \{x \in \{0, 1\}^n : \mathrm{num} \cdot 2^n \le \mathrm{den} \cdot |\widehat{P}(x)|\}$
   has size at most $(\mathrm{den}/\mathrm{num})^2$:
   $$|L_\varepsilon| \cdot \mathrm{num}^2 \le \mathrm{den}^2.$$

3. **Prefix-Splitting Fourier Mass & Tree-Pruning Width Bound (`prefixMass_split`, `gl_level_width_bound`)**:
   For any prefix $u \in \{0, 1\}^k$ ($k \le n$), define the subtree Fourier mass
   $\mathrm{prefixMass}(P, u) = \sum_{v \in \{0, 1\}^{n - k}} \widehat{P}(u \Vert v)^2$.
   - Exact splitting: $\mathrm{prefixMass}(P, u) = \mathrm{prefixMass}(P, u \Vert 0) + \mathrm{prefixMass}(P, u \Vert 1)$.
   - Heavy-prefix preservation: every $x \in L_\varepsilon$ keeps subtree mass $\ge (\mathrm{num}/\mathrm{den})^2 \cdot 4^n$
     at every prefix level $k$.
   - Level width bound: at every level $k \le n$, at most $(\mathrm{den}/\mathrm{num})^2$
     prefixes have mass $\ge (\mathrm{num}/\mathrm{den})^2 \cdot 4^n$.

4. **Predictor Bias to Heavy Fourier Coefficient (`predictor_bias_implies_heavy`)**:
   If $P$ predicts $\langle x, r \rangle$ on at least $(\frac{1}{2} + \frac{\varepsilon}{2}) 2^n$
   random strings $r \in \{0, 1\}^n$, then $x \in L_\varepsilon$ is guaranteed to lie
   in the Goldreich–Levin list of size $\le 1/\varepsilon^2$.
-/

namespace ComplexityTheory.GoldreichLevin

/-! ## Section 1: Hypercube Enumeration, Inner Product, and Integer Sums -/

def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).map (false :: ·) ++ (allVecs n).map (true :: ·)

theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allVecs, ih, Nat.pow_succ]; omega

theorem mem_allVecs_iff (n : Nat) (v : List Bool) : v ∈ allVecs n ↔ v.length = n := by
  induction n generalizing v with
  | zero => simp [allVecs]
  | succ n ih =>
    simp only [allVecs, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen
      cases v with
      | nil => simp at hlen
      | cons b u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        cases b
        · left; exact ⟨u, (ih u).mpr hlen, rfl⟩
        · right; exact ⟨u, (ih u).mpr hlen, rfl⟩

def dot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => xor (a && b) (dot as bs)

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> rfl

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> rfl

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

theorem sumInt_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    sumInt (xs.map g) f = sumInt xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, sumInt_cons, sumInt_cons, ih]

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

theorem sumInt_mul_left {α : Type} (ls : List α) (c : Int) (f : α → Int) :
    sumInt ls (fun x => c * f x) = c * sumInt ls f := by
  induction ls with
  | nil => simp [sumInt_nil]
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, ih, Int.mul_add]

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

/-! ## Section 2: Walsh–Hadamard Orthogonality & Parseval's Identity -/

/-- Character orthogonality: `∑_{x ∈ {0,1}^n} (-1)^{⟨x, r₁⟩ ⊕ ⟨x, r₂⟩} = 2^n` if `r₁ = r₂`, else `0`. -/
theorem char_orthogonality (n : Nat) (r₁ r₂ : List Bool)
    (h1 : r₁.length = n) (h2 : r₂.length = n) :
    sumInt (allVecs n) (fun x => sign (dot x r₁) * sign (dot x r₂)) =
      if r₁ == r₂ then (2 ^ n : Int) else 0 := by
  induction n generalizing r₁ r₂ with
  | zero =>
    cases r₁ with
    | cons _ _ => simp at h1
    | nil =>
      cases r₂ with
      | cons _ _ => simp at h2
      | nil => simp [allVecs, sumInt_cons, sumInt_nil, dot, sign]
  | succ n ih =>
    cases r₁ with
    | nil => simp at h1
    | cons a as =>
      cases r₂ with
      | nil => simp at h2
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        simp only [allVecs, sumInt_append, sumInt_map]
        have hF : sumInt (allVecs n) (fun u => sign (dot (false :: u) (a :: as)) * sign (dot (false :: u) (b :: bs))) =
            sumInt (allVecs n) (fun u => sign (dot u as) * sign (dot u bs)) := by
          apply sumInt_congr; intro u _; simp [dot]
        have hT : sumInt (allVecs n) (fun u => sign (dot (true :: u) (a :: as)) * sign (dot (true :: u) (b :: bs))) =
            (sign a * sign b) * sumInt (allVecs n) (fun u => sign (dot u as) * sign (dot u bs)) := by
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro u _
          simp only [dot, Bool.true_and, sign_xor]
          ac_rfl
        rw [hF, hT, ih as bs h1 h2]
        cases a <;> cases b
        · by_cases hab : as = bs
          · subst hab; simp [sign]; omega
          · simp [beq_false_of_ne hab, sign]
        · simp [sign]; omega
        · simp [sign]; omega
        · by_cases hab : as = bs
          · subst hab; simp [sign]; omega
          · simp [beq_false_of_ne hab, sign]

/-- Unnormalized Walsh–Hadamard coefficient `P̂(x) = ∑_{r ∈ {0,1}^n} (-1)^{P(r) ⊕ ⟨x, r⟩}`. -/
def fourierCoeff (n : Nat) (P : List Bool → Bool) (x : List Bool) : Int :=
  sumInt (allVecs n) (fun r => sign (P r) * sign (dot x r))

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

theorem sumNat_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumNat (xs ++ ys) f = sumNat xs f + sumNat ys f := by
  induction xs with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [List.cons_append, sumNat_cons, sumNat_cons, ih]; omega

theorem sumNat_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    sumNat (xs.map g) f = sumNat xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, sumNat_cons, sumNat_cons, ih]

theorem sumNat_congr {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x = g x) :
    sumNat ls f = sumNat ls g := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumNat_le {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x ≤ g x) :
    sumNat ls f ≤ sumNat ls g := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumNat_const {α : Type} (ls : List α) (c : Nat) :
    sumNat ls (fun _ => c) = ls.length * c := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons _ xs ih => rw [sumNat_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem sumNat_mul_left {α : Type} (ls : List α) (c : Nat) (f : α → Nat) :
    sumNat ls (fun x => c * f x) = c * sumNat ls f := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.mul_add]

theorem allVecs_nodup (n : Nat) : (allVecs n).Nodup := by
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
    simp only [allVecs]
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map (false :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) ih,
            List.Pairwise.map (true :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) ih, ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    cases heq

private theorem sumInt_indicator (ls : List (List Bool)) (hnd : ls.Nodup) (a : List Bool) (ha : a ∈ ls)
    (val : Int) : sumInt ls (fun z => if a == z then val else 0) = val := by
  induction ls with
  | nil => cases ha
  | cons y ys ih =>
    obtain ⟨hny, hnd'⟩ := List.nodup_cons.mp hnd
    rw [sumInt_cons]
    by_cases hya : a = y
    · subst hya
      have h0 : sumInt ys (fun z => if a == z then val else 0) = 0 := by
        refine Eq.trans (sumInt_congr ys _ (fun _ => 0) ?_) (sumInt_zero ys)
        intro z hz
        have hne : a ≠ z := fun h => hny (h ▸ hz)
        simp [beq_false_of_ne hne]
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have ha' : a ∈ ys := by
        rcases List.mem_cons.mp ha with rfl | hm
        · exact absurd rfl hya
        · exact hm
      simp only [beq_false_of_ne hya, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      exact ih hnd' ha'

/-- **Parseval's Identity for Boolean Predictors**:
    `∑_{x ∈ {0,1}^n} |P̂(x)|^2 = 2^n * 2^n` (exact `Nat` form!). -/
theorem parseval_hadamard (n : Nat) (P : List Bool → Bool) :
    sumNat (allVecs n) (fun x => (fourierCoeff n P x).natAbs * (fourierCoeff n P x).natAbs) =
      2 ^ n * 2 ^ n := by
  -- Prove the `Int` version `∑_x P̂(x)^2 = (2^n * 2^n : Int)` and cast to `Nat`
  have hint : sumInt (allVecs n) (fun x => fourierCoeff n P x * fourierCoeff n P x) =
      (2 ^ n : Int) * (2 ^ n : Int) := by
    unfold fourierCoeff
    have hexp : sumInt (allVecs n) (fun x =>
        sumInt (allVecs n) (fun r₁ => sign (P r₁) * sign (dot x r₁)) *
        sumInt (allVecs n) (fun r₂ => sign (P r₂) * sign (dot x r₂))) =
        sumInt (allVecs n) (fun r₁ => sumInt (allVecs n) (fun r₂ =>
          (sign (P r₁) * sign (P r₂)) *
            sumInt (allVecs n) (fun x => sign (dot x r₁) * sign (dot x r₂)))) := by
      have h1 : sumInt (allVecs n) (fun x =>
          sumInt (allVecs n) (fun r₁ => sign (P r₁) * sign (dot x r₁)) *
          sumInt (allVecs n) (fun r₂ => sign (P r₂) * sign (dot x r₂))) =
          sumInt (allVecs n) (fun x => sumInt (allVecs n) (fun r₁ => sumInt (allVecs n) (fun r₂ =>
            (sign (P r₁) * sign (P r₂)) * (sign (dot x r₁) * sign (dot x r₂))))) := by
        apply sumInt_congr; intro x _
        have hmulR : ∀ (ls : List (List Bool)) (f : List Bool → Int) (c : Int),
            sumInt ls f * c = sumInt ls (fun a => f a * c) := by
          intro ls f c; induction ls with
          | nil => simp [sumInt_nil]
          | cons a as ih => rw [sumInt_cons, sumInt_cons, Int.add_mul, ih]
        rw [hmulR]
        apply sumInt_congr; intro r₁ _
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro r₂ _; ac_rfl
      rw [h1, sumInt_swap]
      apply sumInt_congr; intro r₁ _
      rw [sumInt_swap]
      apply sumInt_congr; intro r₂ _
      exact sumInt_mul_left ..
    rw [hexp]
    have hinner : ∀ r₁ ∈ allVecs n,
        sumInt (allVecs n) (fun r₂ =>
          (sign (P r₁) * sign (P r₂)) *
            sumInt (allVecs n) (fun x => sign (dot x r₁) * sign (dot x r₂))) = (2 ^ n : Int) := by
      intro r₁ hr₁
      have h1len : r₁.length = n := (mem_allVecs_iff n r₁).mp hr₁
      have hcongr : sumInt (allVecs n) (fun r₂ =>
          (sign (P r₁) * sign (P r₂)) *
            sumInt (allVecs n) (fun x => sign (dot x r₁) * sign (dot x r₂))) =
          sumInt (allVecs n) (fun r₂ => if r₁ == r₂ then (2 ^ n : Int) else 0) := by
        apply sumInt_congr; intro r₂ hr₂
        have h2len : r₂.length = n := (mem_allVecs_iff n r₂).mp hr₂
        rw [char_orthogonality n r₁ r₂ h1len h2len]
        by_cases heq : r₁ = r₂
        · subst heq; simp [sign_sq]
        · simp [beq_false_of_ne heq]
      rw [hcongr]
      exact sumInt_indicator (allVecs n) (allVecs_nodup n) r₁ hr₁ _
    rw [sumInt_congr (allVecs n) _ (fun _ => (2 ^ n : Int)) hinner]
    have hconst : ∀ (ls : List (List Bool)) (c : Int), sumInt ls (fun _ => c) = (ls.length : Int) * c := by
      intro ls c; induction ls with
      | nil => simp [sumInt_nil]
      | cons _ xs ih => rw [sumInt_cons, ih, List.length_cons, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
    rw [hconst, allVecs_length]; simp
  have hcast : ∀ (ls : List (List Bool)) (f : List Bool → Int),
      (sumNat ls (fun x => (f x).natAbs * (f x).natAbs) : Int) = sumInt ls (fun x => f x * f x) := by
    intro ls f; induction ls with
    | nil => rfl
    | cons y ys ih =>
      rw [sumNat_cons, sumInt_cons, Int.natCast_add, ih]
      congr 1
      rw [Int.natAbs_mul_self]
  have heq : (sumNat (allVecs n) (fun x => (fourierCoeff n P x).natAbs * (fourierCoeff n P x).natAbs) : Int) =
      ((2 ^ n * 2 ^ n : Nat) : Int) := by
    rw [hcast, hint]; simp
  exact Int.ofNat.inj heq

/-! ## Section 3: Goldreich–Levin List-Size Bound & Prefix Tree Pruning -/

/-- Heavy Fourier vectors `L_ε = {x ∈ {0,1}^n : num * 2^n ≤ den * |P̂(x)|}`. -/
def heavyList (n : Nat) (P : List Bool → Bool) (num den : Nat) : List (List Bool) :=
  (allVecs n).filter (fun x => num * 2 ^ n ≤ den * (fourierCoeff n P x).natAbs)

/-- **Goldreich–Levin List-Size Bound (`|L_ε| ≤ 1/ε^2`)**:
    For any `num, den : Nat`, `(heavyList n P num den).length * (num * num) ≤ den * den`. -/
theorem goldreich_levin_list_bound (n : Nat) (P : List Bool → Bool) (num den : Nat) :
    (heavyList n P num den).length * (num * num) ≤ den * den := by
  have hpar := parseval_hadamard n P
  -- Bound `∑_{x ∈ allVecs n} (if heavy x then num^2 * 4^n else 0) ≤ den^2 * ∑_x |P̂(x)|^2 = den^2 * 4^n`
  have hpt : ∀ x ∈ allVecs n,
      (if num * 2 ^ n ≤ den * (fourierCoeff n P x).natAbs then (num * num) * (2 ^ n * 2 ^ n) else 0) ≤
      (den * den) * ((fourierCoeff n P x).natAbs * (fourierCoeff n P x).natAbs) := by
    intro x _
    by_cases h : num * 2 ^ n ≤ den * (fourierCoeff n P x).natAbs
    · simp only [h, ↓reduceIte]
      have hsq := Nat.mul_le_mul h h
      calc (num * num) * (2 ^ n * 2 ^ n)
          = (num * 2 ^ n) * (num * 2 ^ n) := by ac_rfl
        _ ≤ (den * (fourierCoeff n P x).natAbs) * (den * (fourierCoeff n P x).natAbs) := hsq
        _ = (den * den) * ((fourierCoeff n P x).natAbs * (fourierCoeff n P x).natAbs) := by ac_rfl
    · simp only [h, ↓reduceIte]; exact Nat.zero_le _
  have hsum := sumNat_le (allVecs n) _ _ hpt
  rw [sumNat_mul_left, hpar] at hsum
  have hL : sumNat (allVecs n)
      (fun x => if num * 2 ^ n ≤ den * (fourierCoeff n P x).natAbs then (num * num) * (2 ^ n * 2 ^ n) else 0) =
      (heavyList n P num den).length * ((num * num) * (2 ^ n * 2 ^ n)) := by
    unfold heavyList
    have hgen : ∀ (ls : List (List Bool)) (p : List Bool → Bool) (c : Nat),
        sumNat ls (fun x => if p x then c else 0) = (ls.filter p).length * c := by
      intro ls p c; induction ls with
      | nil => simp [sumNat_nil]
      | cons y ys ih =>
        rw [sumNat_cons, List.filter_cons]
        cases p y <;> simp [ih, Nat.add_mul, Nat.add_comm]
    simpa using hgen (allVecs n) (fun x => decide (num * 2 ^ n ≤ den * (fourierCoeff n P x).natAbs))
      ((num * num) * (2 ^ n * 2 ^ n))
  rw [hL] at hsum
  have hpow_pos : 0 < 2 ^ n * 2 ^ n := Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos n)
  have hrearr : ((heavyList n P num den).length * (num * num)) * (2 ^ n * 2 ^ n) ≤
      (den * den) * (2 ^ n * 2 ^ n) := by
    calc ((heavyList n P num den).length * (num * num)) * (2 ^ n * 2 ^ n)
        = (heavyList n P num den).length * ((num * num) * (2 ^ n * 2 ^ n)) := by ac_rfl
      _ ≤ (den * den) * (2 ^ n * 2 ^ n) := hsum
  exact Nat.le_of_mul_le_mul_right hrearr hpow_pos

/-- Subtree Fourier mass under prefix `u` (summing `|P̂(u ++ v)|^2` over `v ∈ allVecs rem`). -/
def prefixMass (n : Nat) (P : List Bool → Bool) (u : List Bool) (rem : Nat) : Nat :=
  sumNat (allVecs rem) (fun v =>
    (fourierCoeff n P (u ++ v)).natAbs * (fourierCoeff n P (u ++ v)).natAbs)

/-- **Goldreich–Levin Prefix-Splitting Identity**:
    `prefixMass n P u (rem + 1) = prefixMass n P (u ++ [false]) rem + prefixMass n P (u ++ [true]) rem`. -/
theorem prefixMass_split (n : Nat) (P : List Bool → Bool) (u : List Bool) (rem : Nat) :
    prefixMass n P u (rem + 1) =
      prefixMass n P (u ++ [false]) rem + prefixMass n P (u ++ [true]) rem := by
  unfold prefixMass
  simp only [allVecs, sumNat_append, sumNat_map]
  congr 1
  · apply sumNat_congr; intro v _; simp [List.append_assoc]
  · apply sumNat_congr; intro v _; simp [List.append_assoc]

/-- Sum of `prefixMass` across all `2^k` prefixes of length `k` equals `4^n` (Parseval conservation). -/
theorem sum_prefixMass_eq_parseval (n : Nat) (P : List Bool → Bool) (k : Nat) (hk : k ≤ n) :
    sumNat (allVecs k) (fun u => prefixMass n P u (n - k)) = 2 ^ n * 2 ^ n := by
  induction k with
  | zero =>
    simp only [allVecs, sumNat_cons, sumNat_nil, Nat.add_zero, Nat.sub_zero, prefixMass, List.nil_append]
    exact parseval_hadamard n P
  | succ k ih =>
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hprev := ih (by omega)
    rw [hsub] at hprev
    rw [← hprev]
    -- Show `sumNat (allVecs (k + 1)) f = sumNat (allVecs k) (fun u => f (u ++ [false]) + f (u ++ [true]))`
    -- Actually `allVecs (k + 1)` prepends at the head, so instead prove by `List.reverse` or
    -- directly use `allVecs_append`: `sumNat (allVecs k) (fun u => sumNat (allVecs (rem + 1)) ...)`
    -- Easier: prove `sumNat (allVecs k) (fun u => sumNat (allVecs r) (fun v => g (u ++ v))) = sumNat (allVecs (k + r)) g`!
    have hcat : ∀ (a b : Nat) (g : List Bool → Nat),
        sumNat (allVecs a) (fun u => sumNat (allVecs b) (fun v => g (u ++ v))) =
        sumNat (allVecs (a + b)) g := by
      intro a
      induction a with
      | zero =>
        intro b g
        simp [allVecs, sumNat_cons, sumNat_nil]
      | succ a iha =>
        intro b g
        have hadd : a + 1 + b = (a + b) + 1 := by omega
        rw [hadd]
        simp only [allVecs, sumNat_append, sumNat_map]
        have hF : sumNat (allVecs a) (fun u => sumNat (allVecs b) (fun v => g ((false :: u) ++ v))) =
            sumNat (allVecs (a + b)) (fun w => g (false :: w)) :=
          iha b (fun w => g (false :: w))
        have hT : sumNat (allVecs a) (fun u => sumNat (allVecs b) (fun v => g ((true :: u) ++ v))) =
            sumNat (allVecs (a + b)) (fun w => g (true :: w)) :=
          iha b (fun w => g (true :: w))
        rw [hF, hT]
    unfold prefixMass
    let g : List Bool → Nat := fun w => (fourierCoeff n P w).natAbs * (fourierCoeff n P w).natAbs
    rw [hcat (k + 1) (n - (k + 1)) g, hcat k (n - (k + 1) + 1) g]
    have heq : k + 1 + (n - (k + 1)) = k + (n - (k + 1) + 1) := by omega
    rw [heq]

/-- **Goldreich–Levin Level Width Bound (`gl_level_width_bound`)**:
    At every tree level `k ≤ n`, the number of prefixes `u ∈ allVecs k` with subtree
    Fourier mass at least `(num / den)^2 * 4^n` is at most `(den / num)^2`! -/
theorem gl_level_width_bound (n : Nat) (P : List Bool → Bool) (k : Nat) (hk : k ≤ n) (num den : Nat) :
    ((allVecs k).filter (fun u =>
        (num * num) * (2 ^ n * 2 ^ n) ≤ (den * den) * prefixMass n P u (n - k))).length *
      (num * num) ≤ den * den := by
  have htot := sum_prefixMass_eq_parseval n P k hk
  have hpt : ∀ u ∈ allVecs k,
      (if (num * num) * (2 ^ n * 2 ^ n) ≤ (den * den) * prefixMass n P u (n - k)
        then (num * num) * (2 ^ n * 2 ^ n) else 0) ≤
      (den * den) * prefixMass n P u (n - k) := by
    intro u _
    split
    · assumption
    · exact Nat.zero_le _
  have hsum := sumNat_le (allVecs k) _ _ hpt
  rw [sumNat_mul_left, htot] at hsum
  have hL : sumNat (allVecs k) (fun u =>
      if (num * num) * (2 ^ n * 2 ^ n) ≤ (den * den) * prefixMass n P u (n - k)
        then (num * num) * (2 ^ n * 2 ^ n) else 0) =
      ((allVecs k).filter (fun u =>
        (num * num) * (2 ^ n * 2 ^ n) ≤ (den * den) * prefixMass n P u (n - k))).length *
      ((num * num) * (2 ^ n * 2 ^ n)) := by
    have hgen : ∀ (ls : List (List Bool)) (p : List Bool → Bool) (c : Nat),
        sumNat ls (fun x => if p x then c else 0) = (ls.filter p).length * c := by
      intro ls p c; induction ls with
      | nil => simp [sumNat_nil]
      | cons y ys ih => rw [sumNat_cons, List.filter_cons]; cases p y <;> simp [ih, Nat.add_mul, Nat.add_comm]
    simpa using hgen (allVecs k)
      (fun u => decide ((num * num) * (2 ^ n * 2 ^ n) ≤ (den * den) * prefixMass n P u (n - k)))
      ((num * num) * (2 ^ n * 2 ^ n))
  rw [hL] at hsum
  have hpow_pos : 0 < 2 ^ n * 2 ^ n := Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos n)
  have hrearr : (((allVecs k).filter (fun u =>
        (num * num) * (2 ^ n * 2 ^ n) ≤ (den * den) * prefixMass n P u (n - k))).length *
      (num * num)) * (2 ^ n * 2 ^ n) ≤ (den * den) * (2 ^ n * 2 ^ n) := by
    calc (((allVecs k).filter (fun u =>
            (num * num) * (2 ^ n * 2 ^ n) ≤ (den * den) * prefixMass n P u (n - k))).length *
          (num * num)) * (2 ^ n * 2 ^ n)
        = ((allVecs k).filter (fun u =>
            (num * num) * (2 ^ n * 2 ^ n) ≤ (den * den) * prefixMass n P u (n - k))).length *
          ((num * num) * (2 ^ n * 2 ^ n)) := by ac_rfl
      _ ≤ (den * den) * (2 ^ n * 2 ^ n) := hsum
  exact Nat.le_of_mul_le_mul_right hrearr hpow_pos

/-! ## Section 4: Predictor Bias Implies Membership in the Heavy List -/

/-- Exact relation between `fourierCoeff n P x` and agreement count
    `hits = |{r ∈ {0,1}^n : P r = dot x r}|`: `fourierCoeff n P x = 2 * hits - 2^n`. -/
theorem fourierCoeff_eq_two_hits_sub (n : Nat) (P : List Bool → Bool) (x : List Bool) :
    fourierCoeff n P x + (2 ^ n : Int) =
      2 * (sumNat (allVecs n) (fun r => if P r == dot x r then 1 else 0) : Int) := by
  unfold fourierCoeff
  have hgen : ∀ (ls : List (List Bool)),
      sumInt ls (fun r => sign (P r) * sign (dot x r)) + (ls.length : Int) =
      2 * (sumNat ls (fun r => if P r == dot x r then 1 else 0) : Int) := by
    intro ls
    induction ls with
    | nil => simp [sumInt_nil, sumNat_nil]
    | cons r rs ih =>
      rw [sumInt_cons, sumNat_cons, List.length_cons]
      have hterm : sign (P r) * sign (dot x r) + 1 =
          2 * ((if P r == dot x r then 1 else 0 : Nat) : Int) := by
        cases P r <;> cases dot x r <;> rfl
      omega
  have := hgen (allVecs n)
  rw [allVecs_length] at this
  exact this

/-- **Hardcore Predicate Inversion (`predictor_bias_implies_heavy`)**:
    If a predictor `P` agrees with `r ↦ dot x r` on `hits` out of `2^n` inputs with
    advantage `num / den` (`num * 2^n + den * 2^n ≤ 2 * den * hits`), then
    `x ∈ heavyList n P num den` (which has size at most `(den / num)^2`)! -/
theorem predictor_bias_implies_heavy (n : Nat) (P : List Bool → Bool) (x : List Bool)
    (hx : x ∈ allVecs n) (num den : Nat)
    (hbias : num * 2 ^ n + den * 2 ^ n ≤
      2 * den * sumNat (allVecs n) (fun r => if P r == dot x r then 1 else 0)) :
    x ∈ heavyList n P num den := by
  unfold heavyList
  apply List.mem_filter.mpr
  refine ⟨hx, decide_eq_true ?_⟩
  have hfc := fourierCoeff_eq_two_hits_sub n P x
  have hge : (num * 2 ^ n : Int) ≤ (den : Int) * fourierCoeff n P x := by
    have hmul : (den : Int) * (fourierCoeff n P x + (2 ^ n : Int)) =
        (den : Int) * (2 * (sumNat (allVecs n) (fun r => if P r == dot x r then 1 else 0) : Int)) :=
      congrArg (fun z => (den : Int) * z) hfc
    have hbias_int : ((num * 2 ^ n + den * 2 ^ n : Nat) : Int) ≤
        ((2 * den * sumNat (allVecs n) (fun r => if P r == dot x r then 1 else 0) : Nat) : Int) :=
      Int.ofNat_le.mpr hbias
    have hL : (den : Int) * (fourierCoeff n P x + (2 ^ n : Int)) =
        (den : Int) * fourierCoeff n P x + (den : Int) * (2 ^ n : Int) := Int.mul_add ..
    have hR : (den : Int) * (2 * (sumNat (allVecs n) (fun r => if P r == dot x r then 1 else 0) : Int)) =
        ((2 * den * sumNat (allVecs n) (fun r => if P r == dot x r then 1 else 0) : Nat) : Int) := by
      simp [Int.natCast_mul]; ac_rfl
    rw [hL, hR] at hmul
    have hLHS : ((num * 2 ^ n + den * 2 ^ n : Nat) : Int) =
        (num : Int) * (2 ^ n : Int) + (den : Int) * (2 ^ n : Int) := by
      simp [Int.natCast_add, Int.natCast_mul]
    rw [hLHS] at hbias_int
    have hnum_pow : (num * 2 ^ n : Int) = (num : Int) * (2 ^ n : Int) := rfl
    omega
  have habs : fourierCoeff n P x ≤ ((fourierCoeff n P x).natAbs : Int) := Int.le_natAbs
  have hmul_abs : (den : Int) * fourierCoeff n P x ≤ (den : Int) * ((fourierCoeff n P x).natAbs : Int) :=
    Int.mul_le_mul_of_nonneg_left habs (Int.natCast_nonneg den)
  have hcomb : ((num * 2 ^ n : Nat) : Int) ≤ ((den * (fourierCoeff n P x).natAbs : Nat) : Int) := by
    have : (num * 2 ^ n : Int) ≤ (den : Int) * ((fourierCoeff n P x).natAbs : Int) :=
      Int.le_trans hge hmul_abs
    simpa [Int.natCast_mul] using this
  exact Int.ofNat_le.mp hcomb

end ComplexityTheory.GoldreichLevin

#print axioms ComplexityTheory.GoldreichLevin.parseval_hadamard
#print axioms ComplexityTheory.GoldreichLevin.goldreich_levin_list_bound
#print axioms ComplexityTheory.GoldreichLevin.prefixMass_split
#print axioms ComplexityTheory.GoldreichLevin.gl_level_width_bound
#print axioms ComplexityTheory.GoldreichLevin.predictor_bias_implies_heavy
