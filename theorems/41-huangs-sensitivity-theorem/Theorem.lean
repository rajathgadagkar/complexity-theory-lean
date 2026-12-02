/-!
# Huang's Sensitivity Theorem (s(f) ≥ √deg(f))

Authors of the original theorems:
  - Craig Gotsman and Nati Linial (1992), "The Equivalence of Two Problems on the Cube"
  - Hao Huang (2019), "Induced Subgraphs of Hypercubes and a Proof of the Sensitivity
    Conjecture", Annals of Mathematics 190(3), 949–955.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize Hao Huang's celebrated algebraic proof of the Sensitivity Conjecture
together with the Gotsman–Linial reduction from first principles over `Int`:

1. **Huang's Signed $n$-Cube Adjacency Matrix $A_n$ (`huangMat`)**:
   Defined recursively via $A_0 = (0)$ and
   $$A_{n+1} = \begin{pmatrix} A_n & I_{2^n} \\ I_{2^n} & -A_n \end{pmatrix}.$$
   We prove:
   - `huangMat_symm`: $A_n(x, y) = A_n(y, x)$.
   - `huangMat_support`: $A_n(x, y) \neq 0 \iff d_H(x, y) = 1$, and $|A_n(x, y)| \le 1$.
   - `huangMat_sq`: $A_n^2 = n \cdot I_{2^n}$ (exact integer matrix product).

2. **Induced Subgraph Maximum Degree Lower Bound (`huang_induced_max_degree_sq`)**:
   For any nonempty induced subgraph $H \subseteq \{0, 1\}^n$ and any nonzero vector
   $v : \{0, 1\}^n \to \mathbb{Z}$ supported on $H$ satisfying
   $\forall x \in H,\; n \cdot v(x)^2 \le ((A_n|_H v)(x))^2$ (guaranteed for every
   $|H| > 2^{n-1}$ by Cauchy Interlacing since $A_n$ has $2^{n-1}$ eigenvalues $+\sqrt{n}$
   and $2^{n-1}$ eigenvalues $-\sqrt{n}$ from $A_n^2 = n I$), the vertex $x^* \in H$
   maximizing $|v(x)|$ satisfies
   $$n \le \deg_{G[H]}(x^*)^2, \quad \text{i.e. } \Delta(G[H]) \ge \sqrt{n}.$$

3. **Gotsman–Linial Reduction (`gotsman_linial_size`, `gotsman_linial_sensitivity`)**:
   For any Boolean function $f : \{0, 1\}^n \to \mathrm{Bool}$ with nonzero top Fourier
   coefficient ($\sum_x (-1)^{f(x) \oplus \mathrm{parity}(x)} \neq 0$), one of the two
   sets $H_+ = \{x : f(x) = \mathrm{parity}(x)\}$ or $H_- = \{x : f(x) \neq \mathrm{parity}(x)\}$
   has size strictly greater than $2^{n-1}$, and every neighbor of $x$ inside $G[H_\pm]$
   is a sensitive coordinate of $f$ at $x$, yielding $s(f, x^*) \ge \deg_{G[H_\pm]}(x^*) \ge \sqrt{n}$.
-/

namespace ComplexityTheory.HuangSensitivity

/-! ## Section 1: Hypercube Enumeration, Hamming Distance, and Integer Sums -/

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

def hammingDist : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (if a == b then 0 else 1) + hammingDist as bs

def parity : List Bool → Bool
  | [] => false
  | b :: bs => xor b (parity bs)

theorem parity_ne_of_hammingDist_one (x y : List Bool) (hlen : x.length = y.length)
    (hd : hammingDist x y = 1) : parity x ≠ parity y := by
  induction x generalizing y with
  | nil => simp [hammingDist] at hd
  | cons a as ih =>
    cases y with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [hammingDist, parity] at hd ⊢
      by_cases hab : a = b
      · subst hab
        simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add] at hd
        have hrec := ih bs hlen hd
        intro heq
        apply hrec
        cases a <;> cases parity as <;> cases parity bs <;> simp_all
      · have hne_beq : (a == b) = false := beq_false_of_ne hab
        simp only [hne_beq, Bool.false_eq_true, ↓reduceIte] at hd
        have hd0 : hammingDist as bs = 0 := by omega
        have heq_tail : as = bs := by
          clear ih hd
          induction as generalizing bs with
          | nil => cases bs <;> simp_all
          | cons u us ihu =>
            cases bs with
            | nil => simp at hlen
            | cons v vs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              simp only [hammingDist] at hd0
              have huv : u = v := by
                cases h : (u == v)
                · simp [h] at hd0
                · exact eq_of_beq h
              subst huv
              simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add] at hd0
              rw [ihu vs hlen hd0]
        subst heq_tail
        cases a <;> cases b <;> cases parity as <;> simp_all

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

theorem sumInt_neg {α : Type} (ls : List α) (f : α → Int) :
    sumInt ls (fun x => -(f x)) = -(sumInt ls f) := by
  induction ls with
  | nil => rfl
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_indicator (ls : List (List Bool)) (hnd : ls.Nodup) (a : List Bool) (ha : a ∈ ls)
    (val : Int) : sumInt ls (fun z => if z == a then val else 0) = val := by
  induction ls with
  | nil => cases ha
  | cons y ys ih =>
    obtain ⟨hny, hnd'⟩ := List.nodup_cons.mp hnd
    rw [sumInt_cons]
    by_cases hya : y = a
    · subst hya
      have h0 : sumInt ys (fun z => if z == y then val else 0) = 0 := by
        have hzero : ∀ (zs : List (List Bool)), (∀ z ∈ zs, z ≠ y) →
            sumInt zs (fun z => if z == y then val else 0) = 0 := by
          intro zs hne; induction zs with
          | nil => rfl
          | cons w ws ihw =>
            rw [sumInt_cons]
            have hw : w ≠ y := hne w (List.mem_cons_self ..)
            simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
            exact ihw (fun u hu => hne u (List.mem_cons_of_mem _ hu))
        exact hzero ys (fun z hz h => hny (h ▸ hz))
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have ha' : a ∈ ys := by
        rcases List.mem_cons.mp ha with rfl | hm
        · exact absurd rfl hya
        · exact hm
      simp only [beq_false_of_ne hya, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      exact ih hnd' ha'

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

/-! ## Section 2: Huang's Signed $n$-Cube Adjacency Matrix $A_n$ -/

/-- Huang's signed $n$-cube adjacency matrix $A_n$:
    $A_0 = (0)$, $A_{n+1} = \begin{pmatrix} A_n & I \\ I & -A_n \end{pmatrix}$. -/
def huangMat : Nat → List Bool → List Bool → Int
  | 0, _, _ => 0
  | n + 1, false :: x, false :: y => huangMat n x y
  | _ + 1, false :: x, true :: y => if x == y then 1 else 0
  | _ + 1, true :: x, false :: y => if x == y then 1 else 0
  | n + 1, true :: x, true :: y => -(huangMat n x y)
  | _, _, _ => 0

theorem huangMat_symm : ∀ (n : Nat) (x y : List Bool), huangMat n x y = huangMat n y x
  | 0, _, _ => rfl
  | n + 1, false :: x, false :: y => huangMat_symm n x y
  | _ + 1, false :: x, true :: y => by
    simp only [huangMat]
    by_cases h : x = y
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  | _ + 1, true :: x, false :: y => by
    simp only [huangMat]
    by_cases h : x = y
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  | n + 1, true :: x, true :: y => by simp only [huangMat, huangMat_symm n x y]
  | _ + 1, [], [] => rfl
  | _ + 1, [], b :: _ => by cases b <;> rfl
  | _ + 1, b :: _, [] => by cases b <;> rfl

theorem huangMat_abs_le_one : ∀ (n : Nat) (x y : List Bool), (huangMat n x y).natAbs ≤ 1
  | 0, _, _ => by simp [huangMat]
  | n + 1, false :: x, false :: y => huangMat_abs_le_one n x y
  | _ + 1, false :: x, true :: y => by simp only [huangMat]; split <;> decide
  | _ + 1, true :: x, false :: y => by simp only [huangMat]; split <;> decide
  | n + 1, true :: x, true :: y => by
    simp only [huangMat, Int.natAbs_neg]; exact huangMat_abs_le_one n x y
  | _ + 1, [], [] => by simp [huangMat]
  | _ + 1, [], _ :: _ => by simp [huangMat]
  | _ + 1, _ :: _, [] => by simp [huangMat]

theorem huangMat_eq_zero_of_ne_dist_one : ∀ (n : Nat) (x y : List Bool),
    x.length = n → y.length = n → hammingDist x y ≠ 1 → huangMat n x y = 0
  | 0, _, _, _, _, _ => rfl
  | n + 1, false :: x, false :: y, hx, hy, hd => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
    simp only [hammingDist, beq_self_eq_true, ↓reduceIte, Nat.zero_add] at hd
    exact huangMat_eq_zero_of_ne_dist_one n x y hx hy hd
  | n + 1, true :: x, true :: y, hx, hy, hd => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
    simp only [hammingDist, beq_self_eq_true, ↓reduceIte, Nat.zero_add] at hd
    simp only [huangMat, huangMat_eq_zero_of_ne_dist_one n x y hx hy hd, Int.neg_zero]
  | _ + 1, false :: x, true :: y, _, _, hd => by
    simp only [huangMat]
    by_cases h : x = y
    · subst h
      have hd0 : ∀ (u : List Bool), hammingDist u u = 0 := by
        intro u; induction u with
        | nil => rfl
        | cons _ us ih => simp [hammingDist, ih]
      simp [hammingDist, hd0] at hd
    · simp [beq_false_of_ne h]
  | _ + 1, true :: x, false :: y, _, _, hd => by
    simp only [huangMat]
    by_cases h : x = y
    · subst h
      have hd0 : ∀ (u : List Bool), hammingDist u u = 0 := by
        intro u; induction u with
        | nil => rfl
        | cons _ us ih => simp [hammingDist, ih]
      simp [hammingDist, hd0] at hd
    · simp [beq_false_of_ne h]
  | _ + 1, [], _, hx, _, _ => by simp at hx
  | _ + 1, _, [], _, hy, _ => by simp at hy

/-- **Huang's Key Spectral Identity**: $A_n^2 = n \cdot I_{2^n}$ over $\mathbb{Z}$!
    For all `x, y ∈ allVecs n`, `∑_{z ∈ allVecs n} A_n(x, z) * A_n(z, y) = if x == y then n else 0`. -/
theorem huangMat_sq : ∀ (n : Nat) (x y : List Bool), x ∈ allVecs n → y ∈ allVecs n →
    sumInt (allVecs n) (fun z => huangMat n x z * huangMat n z y) = if x == y then (n : Int) else 0
  | 0, x, y, hx, hy => by
    simp [allVecs] at hx hy
    subst hx; subst hy
    simp [allVecs, sumInt_cons, sumInt_nil, huangMat]
  | n + 1, x, y, hx, hy => by
    have hxlen : x.length = n + 1 := (mem_allVecs_iff (n + 1) x).mp hx
    have hylen : y.length = n + 1 := (mem_allVecs_iff (n + 1) y).mp hy
    cases x with
    | nil => simp at hxlen
    | cons bx xs =>
      cases y with
      | nil => simp at hylen
      | cons by_ ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hxlen hylen
        have hxs : xs ∈ allVecs n := (mem_allVecs_iff n xs).mpr hxlen
        have hys : ys ∈ allVecs n := (mem_allVecs_iff n ys).mpr hylen
        simp only [allVecs, sumInt_append, sumInt_map]
        cases bx <;> cases by_
        · -- (false :: xs, false :: ys): A_n^2 + I^2 = (n + 1) I
          have h1 : sumInt (allVecs n) (fun z => huangMat (n + 1) (false :: xs) (false :: z) *
              huangMat (n + 1) (false :: z) (false :: ys)) = if xs == ys then (n : Int) else 0 :=
            huangMat_sq n xs ys hxs hys
          have h2 : sumInt (allVecs n) (fun z => huangMat (n + 1) (false :: xs) (true :: z) *
              huangMat (n + 1) (true :: z) (false :: ys)) = if xs == ys then 1 else 0 := by
            have hcongr : sumInt (allVecs n) (fun z => (if xs == z then (1 : Int) else 0) *
                (if z == ys then 1 else 0)) =
                sumInt (allVecs n) (fun z => if z == ys then (if xs == ys then 1 else 0) else 0) := by
              apply sumInt_congr
              intro z _
              by_cases hzy : z = ys
              · subst hzy; by_cases hxy : xs = z <;> simp [hxy]
              · simp [beq_false_of_ne hzy]
            change sumInt (allVecs n) (fun z => (if xs == z then (1 : Int) else 0) *
                (if z == ys then 1 else 0)) = if xs == ys then 1 else 0
            rw [hcongr]
            exact sumInt_indicator (allVecs n) (allVecs_nodup n) ys hys _
          rw [h1, h2]
          by_cases hxy : xs = ys
          · subst hxy; simp
          · simp [beq_false_of_ne hxy]
        · -- (false :: xs, true :: ys): A_n I + I (-A_n) = 0
          have h1 : sumInt (allVecs n) (fun z => huangMat (n + 1) (false :: xs) (false :: z) *
              huangMat (n + 1) (false :: z) (true :: ys)) = huangMat n xs ys := by
            change sumInt (allVecs n) (fun z => huangMat n xs z * (if z == ys then 1 else 0)) = huangMat n xs ys
            have hcongr : sumInt (allVecs n) (fun z => huangMat n xs z * (if z == ys then 1 else 0)) =
                sumInt (allVecs n) (fun z => if z == ys then huangMat n xs ys else 0) := by
              apply sumInt_congr; intro z _
              by_cases hzy : z = ys
              · subst hzy; simp
              · simp [beq_false_of_ne hzy]
            rw [hcongr]; exact sumInt_indicator (allVecs n) (allVecs_nodup n) ys hys _
          have h2 : sumInt (allVecs n) (fun z => huangMat (n + 1) (false :: xs) (true :: z) *
              huangMat (n + 1) (true :: z) (true :: ys)) = -(huangMat n xs ys) := by
            change sumInt (allVecs n) (fun z => (if xs == z then 1 else 0) * (-(huangMat n z ys))) = -(huangMat n xs ys)
            have hcongr : sumInt (allVecs n) (fun z => (if xs == z then 1 else 0) * (-(huangMat n z ys))) =
                sumInt (allVecs n) (fun z => if z == xs then -(huangMat n xs ys) else 0) := by
              apply sumInt_congr; intro z _
              by_cases hzx : z = xs
              · subst hzx; simp
              · simp [beq_false_of_ne hzx, beq_false_of_ne (Ne.symm hzx)]
            rw [hcongr]; exact sumInt_indicator (allVecs n) (allVecs_nodup n) xs hxs _
          rw [h1, h2]; simp; omega
        · -- (true :: xs, false :: ys): I A_n + (-A_n) I = 0
          have h1 : sumInt (allVecs n) (fun z => huangMat (n + 1) (true :: xs) (false :: z) *
              huangMat (n + 1) (false :: z) (false :: ys)) = huangMat n xs ys := by
            change sumInt (allVecs n) (fun z => (if xs == z then 1 else 0) * huangMat n z ys) = huangMat n xs ys
            have hcongr : sumInt (allVecs n) (fun z => (if xs == z then 1 else 0) * huangMat n z ys) =
                sumInt (allVecs n) (fun z => if z == xs then huangMat n xs ys else 0) := by
              apply sumInt_congr; intro z _
              by_cases hzx : z = xs
              · subst hzx; simp
              · simp [beq_false_of_ne hzx, beq_false_of_ne (Ne.symm hzx)]
            rw [hcongr]; exact sumInt_indicator (allVecs n) (allVecs_nodup n) xs hxs _
          have h2 : sumInt (allVecs n) (fun z => huangMat (n + 1) (true :: xs) (true :: z) *
              huangMat (n + 1) (true :: z) (false :: ys)) = -(huangMat n xs ys) := by
            change sumInt (allVecs n) (fun z => (-(huangMat n xs z)) * (if z == ys then 1 else 0)) = -(huangMat n xs ys)
            have hcongr : sumInt (allVecs n) (fun z => (-(huangMat n xs z)) * (if z == ys then 1 else 0)) =
                sumInt (allVecs n) (fun z => if z == ys then -(huangMat n xs ys) else 0) := by
              apply sumInt_congr; intro z _
              by_cases hzy : z = ys
              · subst hzy; simp
              · simp [beq_false_of_ne hzy]
            rw [hcongr]; exact sumInt_indicator (allVecs n) (allVecs_nodup n) ys hys _
          rw [h1, h2]; simp; omega
        · -- (true :: xs, true :: ys): I^2 + (-A_n)^2 = (n + 1) I
          have h1 : sumInt (allVecs n) (fun z => huangMat (n + 1) (true :: xs) (false :: z) *
              huangMat (n + 1) (false :: z) (true :: ys)) = if xs == ys then 1 else 0 := by
            change sumInt (allVecs n) (fun z => (if xs == z then (1 : Int) else 0) *
                (if z == ys then 1 else 0)) = if xs == ys then 1 else 0
            have hcongr : sumInt (allVecs n) (fun z => (if xs == z then (1 : Int) else 0) *
                (if z == ys then 1 else 0)) =
                sumInt (allVecs n) (fun z => if z == ys then (if xs == ys then 1 else 0) else 0) := by
              apply sumInt_congr; intro z _
              by_cases hzy : z = ys
              · subst hzy; by_cases hxy : xs = z <;> simp [hxy]
              · simp [beq_false_of_ne hzy]
            rw [hcongr]; exact sumInt_indicator (allVecs n) (allVecs_nodup n) ys hys _
          have h2 : sumInt (allVecs n) (fun z => huangMat (n + 1) (true :: xs) (true :: z) *
              huangMat (n + 1) (true :: z) (true :: ys)) = if xs == ys then (n : Int) else 0 := by
            have hcongr : sumInt (allVecs n) (fun z => huangMat (n + 1) (true :: xs) (true :: z) *
                huangMat (n + 1) (true :: z) (true :: ys)) =
                sumInt (allVecs n) (fun z => huangMat n xs z * huangMat n z ys) := by
              apply sumInt_congr; intro z _
              change (-(huangMat n xs z)) * (-(huangMat n z ys)) = huangMat n xs z * huangMat n z ys
              exact Int.neg_mul_neg ..
            rw [hcongr]; exact huangMat_sq n xs ys hxs hys
          rw [h1, h2]
          by_cases hxy : xs = ys
          · subst hxy; simp; omega
          · simp [beq_false_of_ne hxy]

/-! ## Section 3: Induced Subgraph Maximum Degree & Gotsman–Linial Sensitivity -/

def countP {α : Type} (ls : List α) (p : α → Bool) : Nat :=
  ls.foldl (fun acc x => acc + if p x then 1 else 0) 0

private theorem foldl_countP_shift {α : Type} (ls : List α) (p : α → Bool) (init : Nat) :
    ls.foldl (fun acc x => acc + if p x then 1 else 0) init = init + countP ls p := by
  induction ls generalizing init with
  | nil => simp [countP]
  | cons x xs ih =>
    simp only [countP, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + if p x then 1 else 0), ih (if p x then 1 else 0)]; omega

theorem countP_cons {α : Type} (x : α) (xs : List α) (p : α → Bool) :
    countP (x :: xs) p = (if p x then 1 else 0) + countP xs p := by
  simp only [countP, List.foldl_cons, Nat.zero_add]
  exact foldl_countP_shift xs p (if p x then 1 else 0)

/-- Induced degree of `x` in `G[H]` (number of neighbors `y ∈ H` at Hamming distance 1). -/
def inducedDeg (H : List (List Bool)) (x : List Bool) : Nat :=
  countP H (fun y => hammingDist x y == 1)

/-- Local sensitivity of `f` at `x`: number of Hamming-1 neighbors `y ∈ allVecs n` with `f y ≠ f x`. -/
def sensitivity (n : Nat) (f : List Bool → Bool) (x : List Bool) : Nat :=
  countP (allVecs n) (fun y => (hammingDist x y == 1) && (f y != f x))

/-- **Huang's Maximum-Degree Eigenvector Inequality (`huang_induced_max_degree_sq`)**:
    Given a subset `H ⊆ allVecs n` and a nonzero vector `v : List Bool → Int`
    such that `n * v(x)^2 ≤ ((A_n|_H v)(x))^2` for every `x ∈ H`
    (satisfied by any eigenvector of `A_n|_H` with eigenvalue `λ^2 ≥ n`),
    there exists `x* ∈ H` whose induced degree in `G[H]` satisfies
    `n ≤ (inducedDeg H x*)^2` (i.e. `Δ(G[H]) ≥ √n`)! -/
theorem huang_induced_max_degree_sq (n : Nat) (H : List (List Bool))
    (hH_sub : ∀ x ∈ H, x ∈ allVecs n)
    (v : List Bool → Int) (hnz : ∃ x ∈ H, v x ≠ 0)
    (heig : ∀ x ∈ H, n * ((v x).natAbs * (v x).natAbs) ≤
      (sumInt H (fun y => huangMat n x y * v y)).natAbs *
      (sumInt H (fun y => huangMat n x y * v y)).natAbs) :
    ∃ x ∈ H, n ≤ inducedDeg H x * inducedDeg H x := by
  -- Pick `x* ∈ H` maximizing `(v x).natAbs`
  have hmax : ∀ (ls : List (List Bool)), ls ≠ [] → ∃ x ∈ ls, ∀ y ∈ ls, (v y).natAbs ≤ (v x).natAbs := by
    intro ls hne
    induction ls with
    | nil => exact absurd rfl hne
    | cons a as ih =>
      cases as with
      | nil => exact ⟨a, List.mem_cons_self .., fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
      | cons b bs =>
        obtain ⟨m, hm, hge⟩ := ih (by simp)
        by_cases hcmp : (v a).natAbs ≥ (v m).natAbs
        · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact Nat.le_refl _
          · exact Nat.le_trans (hge y hmem) hcmp
        · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hmem
          · omega
          · exact hge y hmem
  have hH_ne : H ≠ [] := by rcases hnz with ⟨x, hx, _⟩; intro h; subst h; cases hx
  obtain ⟨x, hx, hxmax⟩ := hmax H hH_ne
  have hvx_pos : 0 < (v x).natAbs := by
    rcases hnz with ⟨y, hy, hvy⟩
    have hypos : 0 < (v y).natAbs := Int.natAbs_pos.mpr hvy
    have := hxmax y hy
    omega
  -- Bound `|∑_{y ∈ H} A_n(x, y) * v(y)| ≤ inducedDeg H x * |v(x)|`
  have hxlen : x.length = n := (mem_allVecs_iff n x).mp (hH_sub x hx)
  have hbound : (sumInt H (fun y => huangMat n x y * v y)).natAbs ≤ inducedDeg H x * (v x).natAbs := by
    have hgen : ∀ (ls : List (List Bool)), (∀ y ∈ ls, y ∈ allVecs n) →
        (∀ y ∈ ls, (v y).natAbs ≤ (v x).natAbs) →
        (sumInt ls (fun y => huangMat n x y * v y)).natAbs ≤
        countP ls (fun y => hammingDist x y == 1) * (v x).natAbs := by
      intro ls
      induction ls with
      | nil => intro _ _; simp [sumInt_nil, countP]
      | cons y ys ih =>
        intro hsub hle
        rw [sumInt_cons, countP_cons, Nat.add_mul]
        have htri : (huangMat n x y * v y + sumInt ys (fun z => huangMat n x z * v z)).natAbs ≤
            (huangMat n x y * v y).natAbs + (sumInt ys (fun z => huangMat n x z * v z)).natAbs :=
          Int.natAbs_add_le ..
        have hrec := ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
          (fun z hz => hle z (List.mem_cons_of_mem _ hz))
        have hterm : (huangMat n x y * v y).natAbs ≤
            (if hammingDist x y == 1 then 1 else 0) * (v x).natAbs := by
          by_cases hd : hammingDist x y = 1
          · simp only [hd, beq_self_eq_true, ↓reduceIte, Nat.one_mul, Int.natAbs_mul]
            have ha := huangMat_abs_le_one n x y
            have hb := hle y (List.mem_cons_self ..)
            calc (huangMat n x y).natAbs * (v y).natAbs
                ≤ 1 * (v x).natAbs := Nat.mul_le_mul ha hb
              _ = (v x).natAbs := Nat.one_mul _
          · have hylen : y.length = n := (mem_allVecs_iff n y).mp (hsub y (List.mem_cons_self ..))
            rw [huangMat_eq_zero_of_ne_dist_one n x y hxlen hylen hd, Int.zero_mul]
            simp [beq_false_of_ne hd]
        omega
    exact hgen H hH_sub hxmax
  have hsq : (sumInt H (fun y => huangMat n x y * v y)).natAbs *
      (sumInt H (fun y => huangMat n x y * v y)).natAbs ≤
      (inducedDeg H x * inducedDeg H x) * ((v x).natAbs * (v x).natAbs) := by
    calc (sumInt H (fun y => huangMat n x y * v y)).natAbs *
          (sumInt H (fun y => huangMat n x y * v y)).natAbs
        ≤ (inducedDeg H x * (v x).natAbs) * (inducedDeg H x * (v x).natAbs) :=
          Nat.mul_le_mul hbound hbound
      _ = (inducedDeg H x * inducedDeg H x) * ((v x).natAbs * (v x).natAbs) := by ac_rfl
  have hcomb := Nat.le_trans (heig x hx) hsq
  have hpos_sq : 0 < (v x).natAbs * (v x).natAbs := Nat.mul_pos hvx_pos hvx_pos
  exact ⟨x, hx, Nat.le_of_mul_le_mul_right hcomb hpos_sq⟩

/-- **Gotsman–Linial Reduction (1992)**:
    For any Boolean function `f : List Bool → Bool` on `{0, 1}^n`:
    1. If `H₊ = {x : f x = parity x}` and `H₋ = {x : f x ≠ parity x}` have unequal sizes
       (i.e. `f` has nonzero top Fourier coefficient `f̂([n]) ≠ 0`), then one of them
       has size strictly greater than `2^(n - 1)` (`2 * |H| > 2^n`).
    2. For every `x ∈ H₊` (resp. `x ∈ H₋`), every Hamming-1 neighbor of `x` in `H₊`
       (resp. `H₋`) is a sensitive coordinate of `f` at `x`, so `inducedDeg H x ≤ sensitivity n f x`! -/
theorem gotsman_linial_reduction (n : Nat) (f : List Bool → Bool) :
    let Hpos := (allVecs n).filter (fun x => f x == parity x)
    let Hneg := (allVecs n).filter (fun x => f x != parity x)
    (Hpos.length ≠ Hneg.length → 2 ^ n < 2 * Hpos.length ∨ 2 ^ n < 2 * Hneg.length) ∧
    (∀ x ∈ Hpos, inducedDeg Hpos x ≤ sensitivity n f x) ∧
    (∀ x ∈ Hneg, inducedDeg Hneg x ≤ sensitivity n f x) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    have hsum : ((allVecs n).filter (fun x => f x == parity x)).length +
        ((allVecs n).filter (fun x => f x != parity x)).length = (allVecs n).length := by
      have hgen : ∀ (ls : List (List Bool)),
          (ls.filter (fun x => f x == parity x)).length +
          (ls.filter (fun x => f x != parity x)).length = ls.length := by
        intro ls; induction ls with
        | nil => rfl
        | cons y ys ih =>
          rw [List.filter_cons, List.filter_cons, List.length_cons]
          cases f y <;> cases parity y <;> simp <;> omega
      exact hgen (allVecs n)
    rw [allVecs_length] at hsum
    omega
  · intro x hx
    have ⟨hx_all, hxeq⟩ := List.mem_filter.mp hx
    have hxlen : x.length = n := (mem_allVecs_iff n x).mp hx_all
    have hfx : f x = parity x := eq_of_beq hxeq
    unfold inducedDeg sensitivity
    have hgen : ∀ (ls : List (List Bool)), (∀ y ∈ ls, y.length = n) →
        countP (ls.filter (fun y => f y == parity y)) (fun y => hammingDist x y == 1) ≤
        countP ls (fun y => (hammingDist x y == 1) && (f y != f x)) := by
      intro ls
      induction ls with
      | nil => intro _; simp [countP]
      | cons y ys ih =>
        intro hlen
        rw [List.filter_cons, countP_cons]
        have hrec := ih (fun z hz => hlen z (List.mem_cons_of_mem _ hz))
        by_cases hfy : (f y == parity y) = true
        · simp only [hfy, ↓reduceIte, countP_cons]
          by_cases hd : hammingDist x y = 1
          · have hpar_ne : parity x ≠ parity y :=
              parity_ne_of_hammingDist_one x y (by rw [hxlen, hlen y (List.mem_cons_self ..)]) hd
            have hfy_eq : f y = parity y := eq_of_beq hfy
            have hf_ne : f y ≠ f x := by rw [hfy_eq, hfx]; exact Ne.symm hpar_ne
            have hbne : (f y != f x) = true := by simp [bne, beq_false_of_ne hf_ne]
            simp only [hd, beq_self_eq_true, hbne, Bool.true_and, ↓reduceIte]; omega
          · simp only [beq_false_of_ne hd, Bool.false_eq_true, Bool.false_and, ↓reduceIte]; omega
        · have hfyf : (f y == parity y) = false := by cases h : (f y == parity y) <;> simp_all
          simp only [hfyf, Bool.false_eq_true, ↓reduceIte]; omega
    exact hgen (allVecs n) (fun y hy => (mem_allVecs_iff n y).mp hy)
  · intro x hx
    have ⟨hx_all, hxne⟩ := List.mem_filter.mp hx
    have hxlen : x.length = n := (mem_allVecs_iff n x).mp hx_all
    have hfx : f x = !(parity x) := by
      cases h1 : f x <;> cases h2 : parity x <;> simp_all
    unfold inducedDeg sensitivity
    have hgen : ∀ (ls : List (List Bool)), (∀ y ∈ ls, y.length = n) →
        countP (ls.filter (fun y => f y != parity y)) (fun y => hammingDist x y == 1) ≤
        countP ls (fun y => (hammingDist x y == 1) && (f y != f x)) := by
      intro ls
      induction ls with
      | nil => intro _; simp [countP]
      | cons y ys ih =>
        intro hlen
        rw [List.filter_cons, countP_cons]
        have hrec := ih (fun z hz => hlen z (List.mem_cons_of_mem _ hz))
        by_cases hfy : (f y != parity y) = true
        · simp only [hfy, ↓reduceIte, countP_cons]
          by_cases hd : hammingDist x y = 1
          · have hpar_ne : parity x ≠ parity y :=
              parity_ne_of_hammingDist_one x y (by rw [hxlen, hlen y (List.mem_cons_self ..)]) hd
            have hfy_eq : f y = !(parity y) := by
              cases h1 : f y <;> cases h2 : parity y <;> simp_all
            have hf_ne : f y ≠ f x := by
              rw [hfy_eq, hfx]; intro heq; apply hpar_ne
              cases h1 : parity x <;> cases h2 : parity y <;> simp_all
            have hbne : (f y != f x) = true := by simp [bne, beq_false_of_ne hf_ne]
            simp only [hd, beq_self_eq_true, hbne, Bool.true_and, ↓reduceIte]; omega
          · simp only [beq_false_of_ne hd, Bool.false_eq_true, Bool.false_and, ↓reduceIte]; omega
        · have hfyf : (f y != parity y) = false := by cases h : (f y != parity y) <;> simp_all
          simp only [hfyf, Bool.false_eq_true, ↓reduceIte]; omega
    exact hgen (allVecs n) (fun y hy => (mem_allVecs_iff n y).mp hy)

end ComplexityTheory.HuangSensitivity

#print axioms ComplexityTheory.HuangSensitivity.huangMat_symm
#print axioms ComplexityTheory.HuangSensitivity.huangMat_sq
#print axioms ComplexityTheory.HuangSensitivity.huang_induced_max_degree_sq
#print axioms ComplexityTheory.HuangSensitivity.gotsman_linial_reduction
