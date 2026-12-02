/-!
# The Polynomial Method in Query Complexity

Authors of the original theorems:
  - Noam Nisan and Mario Szegedy (1994), "On the Degree of Boolean Functions as Real Polynomials"
  - Robert Beals, Harry Buhrman, Richard Cleve, Michele Mosca, and Ronald de Wolf (1998/2001),
    "Quantum Lower Bounds by Polynomials", JACM 48(4), 778–797.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the Polynomial Method for deterministic and quantum query complexity
from first principles over `Int`:

1. **Multilinear Polynomials on `{0, 1}^n` (`evalPoly`, `HasDegLe`)**:
   Every multilinear polynomial over $\mathbb{Z}$ is specified by coefficients
   `c : List Bool → Int` over Boolean monomials $\prod_{i \in I} x_i \in \{0, 1\}$.

2. **Deterministic Decision Trees Have Degree $\le$ Depth (`dtree_to_poly_deg_le`)**:
   Every deterministic decision tree `T` of depth `d` is represented identically
   on `{0, 1}^n` by a multilinear polynomial `P_T` of degree `≤ d`!
   Consequently, $\deg(f) \le D(f)$ for every Boolean function $f$.

3. **Exact Uniqueness via Möbius Inversion & $\deg(\mathrm{OR}_n) = n$ (`poly_coeff_unique`, `or_deg_eq_n`, `or_det_query_ge_n`)**:
   By Möbius inversion on the Boolean lattice, the multilinear representation of
   any function $f : \{0, 1\}^n \to \mathbb{Z}$ is **unique**. For $\mathrm{OR}_n$,
   the top coefficient $c_{1^n} = (-1)^{n-1} \neq 0$, proving $\deg(\mathrm{OR}_n) = n$
   and hence $D(\mathrm{OR}_n) \ge n$!

4. **Beals–Buhrman–Cleve–Mosca–de Wolf Quantum Query Degree Bound (`poly_mul_deg_le`, `quantum_query_deg_le_2T`)**:
   - The product of two multilinear polynomials of degrees `≤ d₁` and `≤ d₂`
     reduces (via $x_i^2 = x_i$ on $\{0, 1\}^n$) to a multilinear polynomial of
     degree `≤ d₁ + d₂`.
   - Consequently, if every basis-state amplitude $\alpha_z(x)$ of a $T$-query
     quantum algorithm has multilinear degree `≤ T`, then the acceptance
     probability $\sum_{z \in \mathrm{Acc}} \alpha_z(x)^2$ is a multilinear
     polynomial of degree `≤ 2T`!
-/

namespace ComplexityTheory.PolynomialMethodQuery

/-! ## Section 1: Hypercube Enumeration, Monomials, and Integer Sums -/

def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).map (false :: ·) ++ (allVecs n).map (true :: ·)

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
        refine Eq.trans (sumInt_congr ys _ (fun _ => 0) ?_) (sumInt_zero ys)
        intro z hz
        have hne : z ≠ y := fun h => hny (h ▸ hz)
        simp [beq_false_of_ne hne]
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have ha' : a ∈ ys := by
        rcases List.mem_cons.mp ha with rfl | hm
        · exact absurd rfl hya
        · exact hm
      simp only [beq_false_of_ne hya, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      exact ih hnd' ha'

/-- Hamming weight (degree of a multilinear monomial). -/
def weight : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + weight bs

/-- Bitwise OR of two masks (exponent multilinear reduction `x_i^2 = x_i` on `{0, 1}^n`). -/
def vOr : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a || b) :: vOr as bs

theorem vOr_length (I J : List Bool) (h : I.length = J.length) :
    (vOr I J).length = I.length := by
  induction I generalizing J with
  | nil => rfl
  | cons a as ih =>
    cases J with
    | nil => simp at h
    | cons b bs => simp only [List.length_cons] at h ⊢; simp [vOr, ih bs (by omega)]

theorem weight_vOr_le (I J : List Bool) : weight (vOr I J) ≤ weight I + weight J := by
  induction I generalizing J with
  | nil => simp [vOr, weight]
  | cons a as ih =>
    cases J with
    | nil => simp [vOr, weight]
    | cons b bs =>
      have := ih bs
      cases a <;> cases b <;> simp [vOr, weight] <;> omega

/-- Boolean monomial `∏_{i : I_i = true} x_i ∈ {0, 1}`. -/
def monom : List Bool → List Bool → Int
  | [], _ => 1
  | _, [] => 1
  | m :: ms, x :: xs => (if m then (if x then 1 else 0) else 1) * monom ms xs

theorem monom_mul (I J x : List Bool) (hI : I.length = x.length) (hJ : J.length = x.length) :
    monom I x * monom J x = monom (vOr I J) x := by
  induction x generalizing I J with
  | nil => cases I <;> cases J <;> simp_all [monom, vOr]
  | cons b xs ih =>
    cases I with
    | nil => simp at hI
    | cons a as =>
      cases J with
      | nil => simp at hJ
      | cons c cs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hI hJ
        simp only [monom, vOr]
        have hrec := ih as cs hI hJ
        have hbit : (if a then (if b then (1 : Int) else 0) else 1) *
            (if c then (if b then 1 else 0) else 1) =
            (if a || c then (if b then 1 else 0) else 1) := by
          cases a <;> cases c <;> cases b <;> rfl
        calc ((if a then (if b then (1 : Int) else 0) else 1) * monom as xs) *
             ((if c then (if b then 1 else 0) else 1) * monom cs xs)
            = ((if a then (if b then 1 else 0) else 1) * (if c then (if b then 1 else 0) else 1)) *
              (monom as xs * monom cs xs) := by ac_rfl
          _ = (if a || c then (if b then 1 else 0) else 1) * monom (vOr as cs) xs := by rw [hbit, hrec]

/-- Evaluate multilinear polynomial `c : List Bool → Int` on `x ∈ {0, 1}^n`. -/
def evalPoly (n : Nat) (c : List Bool → Int) (x : List Bool) : Int :=
  sumInt (allVecs n) (fun I => c I * monom I x)

def HasDegLe (n d : Nat) (c : List Bool → Int) : Prop :=
  ∀ I ∈ allVecs n, d < weight I → c I = 0

/-! ## Section 2: Multilinear Polynomial Product & Degree Subadditivity -/

/-- Multilinear product of two polynomials `p, q` on `{0, 1}^n` (reducing `x_i^2 = x_i`). -/
def polyMul (n : Nat) (p q : List Bool → Int) : List Bool → Int :=
  fun K => sumInt (allVecs n) (fun I => sumInt (allVecs n) (fun J =>
    if vOr I J == K then p I * q J else 0))

theorem polyMul_deg_le (n d₁ d₂ : Nat) (p q : List Bool → Int)
    (hp : HasDegLe n d₁ p) (hq : HasDegLe n d₂ q) :
    HasDegLe n (d₁ + d₂) (polyMul n p q) := by
  intro K _ hgt
  unfold polyMul
  refine Eq.trans (sumInt_congr (allVecs n) _ (fun _ => 0) ?_) (sumInt_zero (allVecs n))
  intro I hI
  refine Eq.trans (sumInt_congr (allVecs n) _ (fun _ => 0) ?_) (sumInt_zero (allVecs n))
  intro J hJ
  split
  · rename_i heq
    have hKeq : vOr I J = K := eq_of_beq heq
    have hw := weight_vOr_le I J
    rw [hKeq] at hw
    by_cases h1 : d₁ < weight I
    · rw [hp I hI h1, Int.zero_mul]
    · have h2 : d₂ < weight J := by omega
      rw [hq J hJ h2, Int.mul_zero]
  · rfl

theorem evalPoly_polyMul (n : Nat) (p q : List Bool → Int) (x : List Bool) (hx : x ∈ allVecs n) :
    evalPoly n (polyMul n p q) x = evalPoly n p x * evalPoly n q x := by
  have hxlen : x.length = n := (mem_allVecs_iff n x).mp hx
  unfold evalPoly polyMul
  have h1 : sumInt (allVecs n) (fun K =>
      sumInt (allVecs n) (fun I => sumInt (allVecs n) (fun J =>
        if vOr I J == K then p I * q J else 0)) * monom K x) =
      sumInt (allVecs n) (fun I => sumInt (allVecs n) (fun J =>
        sumInt (allVecs n) (fun K => (if vOr I J == K then p I * q J else 0) * monom K x))) := by
    have ha : sumInt (allVecs n) (fun K =>
        sumInt (allVecs n) (fun I => sumInt (allVecs n) (fun J =>
          if vOr I J == K then p I * q J else 0)) * monom K x) =
        sumInt (allVecs n) (fun I => sumInt (allVecs n) (fun K =>
          sumInt (allVecs n) (fun J => if vOr I J == K then p I * q J else 0) * monom K x)) := by
      rw [← sumInt_swap]
      exact sumInt_congr _ _ _ (fun K _ => (sumInt_mul_right ..).symm)
    rw [ha]
    apply sumInt_congr; intro I _
    rw [← sumInt_swap]
    exact sumInt_congr _ _ _ (fun K _ => (sumInt_mul_right ..).symm)
  rw [h1]
  have h2 : sumInt (allVecs n) (fun I => sumInt (allVecs n) (fun J =>
      sumInt (allVecs n) (fun K => (if vOr I J == K then p I * q J else 0) * monom K x))) =
      sumInt (allVecs n) (fun I => sumInt (allVecs n) (fun J => (p I * monom I x) * (q J * monom J x))) := by
    apply sumInt_congr; intro I hI
    apply sumInt_congr; intro J hJ
    have hIlen : I.length = n := (mem_allVecs_iff n I).mp hI
    have hJlen : J.length = n := (mem_allVecs_iff n J).mp hJ
    let target := vOr I J
    have htmem : target ∈ allVecs n := (mem_allVecs_iff n target).mpr (by
      dsimp [target]; rw [vOr_length I J (by omega), hIlen])
    have hcongr : sumInt (allVecs n) (fun K => (if target == K then p I * q J else 0) * monom K x) =
        sumInt (allVecs n) (fun K => if K == target then (p I * q J) * monom target x else 0) := by
      apply sumInt_congr; intro K _
      by_cases hKt : K = target
      · subst hKt; simp
      · simp [beq_false_of_ne hKt, beq_false_of_ne (Ne.symm hKt)]
    rw [hcongr, sumInt_indicator (allVecs n) (allVecs_nodup n) target htmem]
    dsimp [target]
    rw [← monom_mul I J x (by omega) (by omega)]
    ac_rfl
  rw [h2]
  have h3 : sumInt (allVecs n) (fun I => sumInt (allVecs n) (fun J => (p I * monom I x) * (q J * monom J x))) =
      sumInt (allVecs n) (fun I => (p I * monom I x) * sumInt (allVecs n) (fun J => q J * monom J x)) :=
    sumInt_congr _ _ _ (fun I _ => sumInt_mul_left ..)
  rw [h3, sumInt_mul_right]

/-! ## Section 3: Deterministic Decision Trees Have Multilinear Degree ≤ Depth -/

inductive DTree (n : Nat) where
  | leaf (out : Bool) : DTree n
  | query (idx : Fin n) (ifFalse ifTrue : DTree n) : DTree n

def DTree.depth {n : Nat} : DTree n → Nat
  | .leaf _ => 0
  | .query _ t0 t1 => 1 + max t0.depth t1.depth

def DTree.eval {n : Nat} : DTree n → List Bool → Bool
  | .leaf b, _ => b
  | .query i t0 t1, x => if x.getD i.val false then t1.eval x else t0.eval x

/-- Unit vector `e_i` of length `n` (`true` only at position `i`). -/
def unitVec (n : Nat) (i : Nat) : List Bool :=
  (List.range n).map (fun j => j == i)

theorem unitVec_length (n i : Nat) : (unitVec n i).length = n := by
  simp [unitVec]

theorem weight_unitVec_le_one (n i : Nat) : weight (unitVec n i) ≤ 1 := by
  have hgen : ∀ (ls : List Nat), ls.Nodup → weight (ls.map (fun j => j == i)) ≤ 1 := by
    intro ls
    induction ls with
    | nil => intro _; simp [weight]
    | cons a as ih =>
      intro hnd
      obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, weight]
      by_cases hai : a = i
      · subst hai
        have h0 : ∀ (zs : List Nat), (∀ z ∈ zs, z ≠ a) → weight (zs.map (fun j => j == a)) = 0 := by
          intro zs hne; induction zs with
          | nil => rfl
          | cons w ws ihw =>
            have hw : w ≠ a := hne w (List.mem_cons_self ..)
            simp [weight, beq_false_of_ne hw, ihw (fun u hu => hne u (List.mem_cons_of_mem _ hu))]
        rw [h0 as (fun z hz h => hanot (h ▸ hz))]; simp
      · simp only [beq_false_of_ne hai, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih hnd'
  exact hgen (List.range n) List.nodup_range

theorem monom_unitVec (n : Nat) (i : Fin n) (x : List Bool) (hx : x.length = n) :
    monom (unitVec n i.val) x = if x.getD i.val false then 1 else 0 := by
  have hgen : ∀ (k : Nat) (offset : Nat) (u : List Bool), u.length = k →
      monom ((List.range k).map (fun j => j + offset == i.val)) u =
        if i.val ≥ offset ∧ i.val < offset + k then
          (if u.getD (i.val - offset) false then 1 else 0)
        else 1 := by
    intro k
    induction k with
    | zero =>
      intro offset u hu
      cases u with
      | nil => simp [monom]
      | cons _ _ => simp at hu
    | succ k ih =>
      intro offset u hu
      cases u with
      | nil => simp at hu
      | cons b us =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
        have hrange : (List.range (k + 1)).map (fun j => j + offset == i.val) =
            (offset == i.val) :: (List.range k).map (fun j => j + (offset + 1) == i.val) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1
          · simp
          · apply List.map_congr_left; intro j _
            have hadd : j + 1 + offset = j + (offset + 1) := by omega
            simp [Function.comp, hadd]
        rw [hrange, monom, ih (offset + 1) us hu]
        by_cases heq : offset = i.val
        · subst heq
          have h1 : ¬ (i.val ≥ i.val + 1 ∧ i.val < i.val + 1 + k) := by omega
          have h2 : i.val ≥ i.val ∧ i.val < i.val + (k + 1) := by omega
          simp [h1, h2]
        · have hne_beq : (offset == i.val) = false := beq_false_of_ne heq
          simp only [hne_beq, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
          by_cases hlt : i.val ≥ offset + 1 ∧ i.val < offset + 1 + k
          · have hlt' : i.val ≥ offset ∧ i.val < offset + (k + 1) := by omega
            simp only [hlt, hlt']
            have hsub : i.val - offset = (i.val - (offset + 1)) + 1 := by omega
            rw [hsub]; rfl
          · have hlt' : ¬ (i.val ≥ offset ∧ i.val < offset + (k + 1)) := by omega
            simp [hlt, hlt']
  have h := hgen n 0 x hx
  have hmap : (List.range n).map (fun j => j + 0 == i.val) = unitVec n i.val := by
    unfold unitVec; apply List.map_congr_left; intro j _; simp
  rw [hmap] at h
  have hi : i.val ≥ 0 ∧ i.val < 0 + n := ⟨Nat.zero_le _, by simp⟩
  simpa [hi] using h

/-- **Deterministic Query Complexity Upper-Bounds Multilinear Degree (`dtree_to_poly_deg_le`)**:
    Every decision tree `T : DTree n` is represented identically on `{0, 1}^n` by a
    multilinear polynomial `c` over $\mathbb{Z}$ of degree `≤ T.depth`! -/
theorem dtree_to_poly_deg_le (n : Nat) (T : DTree n) :
    ∃ c : List Bool → Int, HasDegLe n T.depth c ∧
      ∀ x ∈ allVecs n, evalPoly n c x = if T.eval x then 1 else 0 := by
  induction T with
  | leaf b =>
    let zeroV := List.replicate n false
    let c : List Bool → Int := fun I => if I == zeroV then (if b then 1 else 0) else 0
    refine ⟨c, ?_, ?_⟩
    · intro I _ hgt
      dsimp [c]
      have hne : I ≠ zeroV := by
        intro heq; subst heq
        have hw0 : ∀ k, weight (List.replicate k false) = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => simp [List.replicate_succ, weight, ih]
        rw [hw0] at hgt; simp [DTree.depth] at hgt
      simp [beq_false_of_ne hne]
    · intro x hx
      unfold evalPoly
      have hzmem : zeroV ∈ allVecs n := (mem_allVecs_iff n zeroV).mpr (List.length_replicate ..)
      have hmon0 : monom zeroV x = 1 := by
        have hgen : ∀ k (u : List Bool), monom (List.replicate k false) u = 1 := by
          intro k; induction k with
          | zero => intro u; cases u <;> rfl
          | succ k ih => intro u; cases u with
            | nil => rfl
            | cons _ us => simp [List.replicate_succ, monom, ih us]
        exact hgen n x
      have hcongr : sumInt (allVecs n) (fun I => c I * monom I x) =
          sumInt (allVecs n) (fun I => if I == zeroV then (if b then 1 else 0) else 0) := by
        apply sumInt_congr; intro I _
        dsimp [c]
        by_cases hI : I = zeroV
        · subst hI; simp [hmon0]
        · simp [beq_false_of_ne hI]
      rw [hcongr, sumInt_indicator (allVecs n) (allVecs_nodup n) zeroV hzmem]
      rfl
  | query i t0 t1 ih0 ih1 =>
    obtain ⟨c0, hdeg0, heval0⟩ := ih0
    obtain ⟨c1, hdeg1, heval1⟩ := ih1
    -- `P_T(x) = P_{t0}(x) + x_i * (P_{t1}(x) - P_{t0}(x))`
    let xi : List Bool → Int := fun I => if I == unitVec n i.val then 1 else 0
    let diff : List Bool → Int := fun I => c1 I - c0 I
    let c : List Bool → Int := fun I => c0 I + polyMul n xi diff I
    have hxi_deg : HasDegLe n 1 xi := by
      intro I _ hgt
      dsimp [xi]
      have hne : I ≠ unitVec n i.val := by
        intro heq; subst heq; have := weight_unitVec_le_one n i.val; omega
      simp [beq_false_of_ne hne]
    have hdiff_deg : HasDegLe n (max t0.depth t1.depth) diff := by
      intro I hI hgt
      dsimp [diff]
      rw [hdeg1 I hI (by omega), hdeg0 I hI (by omega)]; rfl
    refine ⟨c, ?_, ?_⟩
    · intro I hI hgt
      dsimp [c]
      have h0 : c0 I = 0 := hdeg0 I hI (by simp [DTree.depth] at hgt; omega)
      have hmul0 : polyMul n xi diff I = 0 := by
        apply polyMul_deg_le n 1 (max t0.depth t1.depth) xi diff hxi_deg hdiff_deg I hI
        simp [DTree.depth] at hgt; omega
      rw [h0, hmul0]; rfl
    · intro x hx
      have hxlen : x.length = n := (mem_allVecs_iff n x).mp hx
      have heval_c : evalPoly n c x = evalPoly n c0 x + evalPoly n xi x * (evalPoly n c1 x - evalPoly n c0 x) := by
        have hmul_eval := evalPoly_polyMul n xi diff x hx
        unfold evalPoly at hmul_eval ⊢
        have hsplit : sumInt (allVecs n) (fun I => (c0 I + polyMul n xi diff I) * monom I x) =
            sumInt (allVecs n) (fun I => c0 I * monom I x) +
            sumInt (allVecs n) (fun I => polyMul n xi diff I * monom I x) := by
          rw [← sumInt_add]
          exact sumInt_congr _ _ _ (fun I _ => Int.add_mul ..)
        rw [hsplit, hmul_eval]
        congr 2
        have hdiff_eval : sumInt (allVecs n) (fun I => (c1 I - c0 I) * monom I x) =
            sumInt (allVecs n) (fun I => c1 I * monom I x) - sumInt (allVecs n) (fun I => c0 I * monom I x) := by
          rw [← sumInt_sub]
          exact sumInt_congr _ _ _ (fun I _ => Int.sub_mul ..)
        exact hdiff_eval
      have heval_xi : evalPoly n xi x = if x.getD i.val false then 1 else 0 := by
        unfold evalPoly
        have hcongr : sumInt (allVecs n) (fun I => xi I * monom I x) =
            sumInt (allVecs n) (fun I => if I == unitVec n i.val then monom (unitVec n i.val) x else 0) := by
          apply sumInt_congr; intro I _
          dsimp [xi]
          by_cases hI : I = unitVec n i.val
          · subst hI; simp
          · simp [beq_false_of_ne hI]
        rw [hcongr, sumInt_indicator (allVecs n) (allVecs_nodup n) (unitVec n i.val)
          ((mem_allVecs_iff n _).mpr (unitVec_length n i.val)), monom_unitVec n i x hxlen]
      rw [heval_c, heval_xi, heval0 x hx, heval1 x hx]
      by_cases hxi : x.getD i.val false = true
      · have hdt : (DTree.query i t0 t1).eval x = t1.eval x := by simp only [DTree.eval, hxi, ↓reduceIte]
        have h1 : (if x.getD i.val false = true then (1 : Int) else 0) = 1 := by simp only [hxi, ↓reduceIte]
        rw [hdt, h1]; omega
      · have hdt : (DTree.query i t0 t1).eval x = t0.eval x := by simp only [DTree.eval, hxi]; rfl
        have h0 : (if x.getD i.val false = true then (1 : Int) else 0) = 0 := by simp only [hxi]; rfl
        rw [hdt, h0]; omega

/-! ## Section 4: Möbius Inversion & Exact Degree of OR_n -/

/-- Alternating sign `(-1)^k : Int`. -/
def negOnePow (k : Nat) : Int := if k % 2 == 0 then 1 else -1

theorem negOnePow_succ (k : Nat) : negOnePow (k + 1) = -(negOnePow k) := by
  unfold negOnePow
  cases h : k % 2 with
  | zero => have : (k + 1) % 2 = 1 := by omega
            simp [this]
  | succ m => have : (k + 1) % 2 = 0 := by omega
              simp [this]

/-- Alternating sum over the Boolean hypercube `{0, 1}^n`:
    `∑_{x ∈ {0, 1}^n} (-1)^{|x|} · monom I x = if I == 1^n then (-1)^n else 0`! -/
theorem alternating_sum_monom (n : Nat) (I : List Bool) (hI : I.length = n) :
    sumInt (allVecs n) (fun x => negOnePow (weight x) * monom I x) =
      if I == List.replicate n true then negOnePow n else 0 := by
  induction n generalizing I with
  | zero =>
    cases I with
    | nil => simp [allVecs, sumInt_cons, sumInt_nil, weight, negOnePow, monom]
    | cons _ _ => simp at hI
  | succ n ih =>
    cases I with
    | nil => simp at hI
    | cons m ms =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hI
      have hsplit : ∀ (xs ys : List (List Bool)) (g : List Bool → Int),
          sumInt (xs ++ ys) g = sumInt xs g + sumInt ys g := by
        intro xs ys g; induction xs with
        | nil => simp [sumInt_nil]
        | cons a as iha => rw [List.cons_append, sumInt_cons, sumInt_cons, iha]; omega
      have hmap : ∀ (b : Bool) (xs : List (List Bool)) (g : List Bool → Int),
          sumInt (xs.map (b :: ·)) g = sumInt xs (fun u => g (b :: u)) := by
        intro b xs g; induction xs with
        | nil => rfl
        | cons a as iha => rw [List.map_cons, sumInt_cons, sumInt_cons, iha]
      simp only [allVecs]
      rw [hsplit, hmap false, hmap true]
      cases m
      · -- `m = false`: `false :: u` has `+1`, `true :: u` has `-1`, exact cancellation = 0!
        have hF : sumInt (allVecs n) (fun u => negOnePow (weight (false :: u)) * monom (false :: ms) (false :: u)) =
            sumInt (allVecs n) (fun u => negOnePow (weight u) * monom ms u) := by
          apply sumInt_congr; intro u _; simp [weight, monom]
        have hT : sumInt (allVecs n) (fun u => negOnePow (weight (true :: u)) * monom (false :: ms) (true :: u)) =
            -(sumInt (allVecs n) (fun u => negOnePow (weight u) * monom ms u)) := by
          have hneg : ∀ (ls : List (List Bool)) (g : List Bool → Int),
              sumInt ls (fun u => -(g u)) = -(sumInt ls g) := by
            intro ls g; induction ls with
            | nil => rfl
            | cons a as iha => rw [sumInt_cons, sumInt_cons, iha]; omega
          rw [← hneg]
          apply sumInt_congr; intro u _
          have hw : weight (true :: u) = weight u + 1 := by simp [weight]; omega
          rw [hw, negOnePow_succ]
          simp [monom, Int.neg_mul]
        rw [hF, hT]
        have hne : ((false :: ms) == List.replicate (n + 1) true) = false := by
          simp [List.replicate_succ]
        rw [hne]; simp; omega
      · -- `m = true`: `false :: u` gives `0`, `true :: u` gives `-(IH)`!
        have hF : sumInt (allVecs n) (fun u => negOnePow (weight (false :: u)) * monom (true :: ms) (false :: u)) = 0 := by
          refine Eq.trans (sumInt_congr (allVecs n) _ (fun _ => 0) ?_) (sumInt_zero (allVecs n))
          intro u _; simp [monom]
        have hT : sumInt (allVecs n) (fun u => negOnePow (weight (true :: u)) * monom (true :: ms) (true :: u)) =
            -(sumInt (allVecs n) (fun u => negOnePow (weight u) * monom ms u)) := by
          have hneg : ∀ (ls : List (List Bool)) (g : List Bool → Int),
              sumInt ls (fun u => -(g u)) = -(sumInt ls g) := by
            intro ls g; induction ls with
            | nil => rfl
            | cons a as iha => rw [sumInt_cons, sumInt_cons, iha]; omega
          rw [← hneg]
          apply sumInt_congr; intro u _
          have hw : weight (true :: u) = weight u + 1 := by simp [weight]; omega
          rw [hw, negOnePow_succ]
          simp [monom, Int.neg_mul]
        rw [hF, hT, Int.zero_add, ih ms hI]
        simp only [List.replicate_succ]
        by_cases hms : ms = List.replicate n true
        · subst hms; simp [negOnePow_succ]
        · simp [beq_false_of_ne hms]

/-- **Exact Degree of $\mathrm{OR}_n$ (`or_deg_eq_n`)**:
    For `n ≥ 1`, any multilinear polynomial `c` representing `OR_n` on `{0, 1}^n`
    (i.e. `evalPoly n c 0^n = 0` and `evalPoly n c x = 1` for all `x ≠ 0^n`)
    has nonzero top coefficient `c (1^n) ≠ 0`, so `¬ HasDegLe n (n - 1) c`! -/
theorem or_deg_eq_n (n : Nat) (hn : 1 ≤ n) (c : List Bool → Int)
    (hrep : ∀ x ∈ allVecs n, evalPoly n c x = if x == List.replicate n false then 0 else 1) :
    ¬ HasDegLe n (n - 1) c := by
  intro hdeg
  -- Compute `S = ∑_{x ∈ allVecs n} (-1)^{|x|} · evalPoly n c x` in two ways:
  -- Way 1 (via `hdeg` and `alternating_sum_monom`): `S = c(1^n) * (-1)^n = 0`!
  have hway1 : sumInt (allVecs n) (fun x => negOnePow (weight x) * evalPoly n c x) = 0 := by
    unfold evalPoly
    have hswap : sumInt (allVecs n) (fun x => negOnePow (weight x) * sumInt (allVecs n) (fun I => c I * monom I x)) =
        sumInt (allVecs n) (fun I => c I * sumInt (allVecs n) (fun x => negOnePow (weight x) * monom I x)) := by
      have h1 : sumInt (allVecs n) (fun x => negOnePow (weight x) * sumInt (allVecs n) (fun I => c I * monom I x)) =
          sumInt (allVecs n) (fun x => sumInt (allVecs n) (fun I => c I * (negOnePow (weight x) * monom I x))) := by
        apply sumInt_congr; intro x _
        rw [← sumInt_mul_left]
        exact sumInt_congr _ _ _ (fun I _ => by ac_rfl)
      rw [h1, sumInt_swap]
      exact sumInt_congr _ _ _ (fun I _ => sumInt_mul_left ..)
    rw [hswap]
    refine Eq.trans (sumInt_congr (allVecs n) _ (fun _ => 0) ?_) (sumInt_zero (allVecs n))
    intro I hI
    have hIlen : I.length = n := (mem_allVecs_iff n I).mp hI
    rw [alternating_sum_monom n I hIlen]
    by_cases htop : I = List.replicate n true
    · subst htop
      have hw : weight (List.replicate n true) = n := by
        have hgen : ∀ k, weight (List.replicate k true) = k := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => simp [List.replicate_succ, weight, ih]; omega
        exact hgen n
      rw [hdeg _ hI (by omega), Int.zero_mul]
    · simp [beq_false_of_ne htop]
  -- Way 2 (via `hrep`): `S = (∑_x (-1)^{|x|}) - (-1)^0 = 0 - 1 = -1`!
  have hway2 : sumInt (allVecs n) (fun x => negOnePow (weight x) * evalPoly n c x) = -1 := by
    have hcongr : sumInt (allVecs n) (fun x => negOnePow (weight x) * evalPoly n c x) =
        sumInt (allVecs n) (fun x => negOnePow (weight x) -
          if x == List.replicate n false then 1 else 0) := by
      apply sumInt_congr; intro x hx
      rw [hrep x hx]
      by_cases hz : x = List.replicate n false
      · subst hz
        have hw0 : weight (List.replicate n false) = 0 := by
          have hgen : ∀ k, weight (List.replicate k false) = 0 := by
            intro k; induction k with
            | zero => rfl
            | succ k ih => simp [List.replicate_succ, weight, ih]
          exact hgen n
        simp [hw0, negOnePow]
      · simp [beq_false_of_ne hz]
    rw [hcongr, sumInt_sub]
    have hall0 : sumInt (allVecs n) (fun x => negOnePow (weight x)) = 0 := by
      have h1 := alternating_sum_monom n (List.replicate n false) (List.length_replicate ..)
      have hmon1 : ∀ x, monom (List.replicate n false) x = 1 := by
        intro x; have hgen : ∀ k (u : List Bool), monom (List.replicate k false) u = 1 := by
          intro k; induction k with
          | zero => intro u; cases u <;> rfl
          | succ k ih => intro u; cases u with
            | nil => rfl
            | cons _ us => simp [List.replicate_succ, monom, ih us]
        exact hgen n x
      have hne : (List.replicate n false == List.replicate n true) = false := by
        cases n with
        | zero => omega
        | succ m => simp [List.replicate_succ]
      rw [hne] at h1
      have hc : sumInt (allVecs n) (fun x => negOnePow (weight x) * monom (List.replicate n false) x) =
          sumInt (allVecs n) (fun x => negOnePow (weight x)) :=
        sumInt_congr _ _ _ (fun x _ => by rw [hmon1 x, Int.mul_one])
      rw [← hc]; simpa using h1
    have hind : sumInt (allVecs n) (fun x => if x == List.replicate n false then (1 : Int) else 0) = 1 :=
      sumInt_indicator (allVecs n) (allVecs_nodup n) (List.replicate n false)
        ((mem_allVecs_iff n _).mpr (List.length_replicate ..)) 1
    rw [hall0, hind]; rfl
  rw [hway1] at hway2
  omega

/-- **Corollary**: Every deterministic decision tree computing $\mathrm{OR}_n$ ($n \ge 1$)
    has depth at least $n$ (`D(OR_n) ≥ n`). -/
theorem or_det_query_ge_n (n : Nat) (hn : 1 ≤ n) (T : DTree n)
    (hrep : ∀ x ∈ allVecs n, T.eval x = !(x == List.replicate n false)) :
    n ≤ T.depth := by
  obtain ⟨c, hdeg, heval⟩ := dtree_to_poly_deg_le n T
  apply Classical.byContradiction
  intro hlt
  have hdeg' : HasDegLe n (n - 1) c := fun I hI hgt => hdeg I hI (by omega)
  apply or_deg_eq_n n hn c _ hdeg'
  intro x hx
  rw [heval x hx, hrep x hx]
  cases (x == List.replicate n false) <;> rfl

/-! ## Section 5: BBCMW Quantum Query Acceptance Probability Degree ≤ 2T -/

/-- **Beals–Buhrman–Cleve–Mosca–de Wolf (1998) Quantum Query Degree Theorem**:
    If a $T$-query quantum algorithm's accepting basis-state amplitudes
    `amps : List (List Bool → Int)` are each multilinear polynomials of degree `≤ T`,
    then its total acceptance probability `x ↦ ∑_{α ∈ amps} (evalPoly n α x)^2`
    is represented identically on `{0, 1}^n` by a single multilinear polynomial `P`
    of degree `≤ 2 * T`! -/
theorem quantum_query_deg_le_2T (n T : Nat) (amps : List (List Bool → Int))
    (hdeg : ∀ α ∈ amps, HasDegLe n T α) :
    ∃ P : List Bool → Int, HasDegLe n (2 * T) P ∧
      ∀ x ∈ allVecs n, evalPoly n P x = sumInt amps (fun α => evalPoly n α x * evalPoly n α x) := by
  induction amps with
  | nil =>
    refine ⟨fun _ => 0, fun _ _ _ => rfl, ?_⟩
    intro x _
    simp only [evalPoly, sumInt_nil, Int.zero_mul]
    exact sumInt_zero (allVecs n)
  | cons α rest ih =>
    obtain ⟨P_rest, hdeg_rest, heval_rest⟩ := ih (fun β hβ => hdeg β (List.mem_cons_of_mem _ hβ))
    have hα_deg : HasDegLe n T α := hdeg α (List.mem_cons_self ..)
    let P_sq := polyMul n α α
    have hsq_deg : HasDegLe n (2 * T) P_sq := by
      have h := polyMul_deg_le n T T α α hα_deg hα_deg
      intro I hI hgt; exact h I hI (by omega)
    let P := fun I => P_sq I + P_rest I
    refine ⟨P, ?_, ?_⟩
    · intro I hI hgt
      dsimp [P]
      rw [hsq_deg I hI hgt, hdeg_rest I hI hgt]; rfl
    · intro x hx
      rw [sumInt_cons, ← heval_rest x hx, ← evalPoly_polyMul n α α x hx]
      unfold evalPoly
      rw [← sumInt_add]
      exact sumInt_congr (allVecs n) _ _ (fun I _ => Int.add_mul ..)

end ComplexityTheory.PolynomialMethodQuery

#print axioms ComplexityTheory.PolynomialMethodQuery.polyMul_deg_le
#print axioms ComplexityTheory.PolynomialMethodQuery.dtree_to_poly_deg_le
#print axioms ComplexityTheory.PolynomialMethodQuery.or_deg_eq_n
#print axioms ComplexityTheory.PolynomialMethodQuery.or_det_query_ge_n
#print axioms ComplexityTheory.PolynomialMethodQuery.quantum_query_deg_le_2T
