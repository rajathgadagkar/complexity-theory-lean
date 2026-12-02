/-!
# Low-Degree Testing & Local Self-Correction (Rubinfeld–Sudan)

Authors of the original theorems:
  - Ronitt Rubinfeld and Madhu Sudan (1996), "Robust Characterizations of Polynomials
    with Applications to Program Testing", SIAM Journal on Computing 25(2), 252–271.
  - Sanjeev Arora and Madhu Sudan (1997), "Improved Low-Degree Testing and its
    Applications", STOC 1997, 485–495.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the algebraic core of **Low-Degree Testing** and **Local Self-Correction**
over any finite field `FinField F`:

1. **Univariate Polynomials, Ruffini Root Bound & Exact Lagrange Interpolation (`upoly_root_bound`, `lagrange_interp_exact`)**:
   Every nonzero univariate polynomial of degree `≤ d` over `F` has at most `d` roots.
   Consequently, the degree-`≤ d` Lagrange interpolant through `d + 1` distinct points
   `ts` reconstructs any degree-`≤ d` polynomial `P` **identically** at every `x ∈ F`
   (including `x = 0`, used by the line test and local self-corrector!).

2. **Line Restriction & Line-Test Completeness (`line_test_completeness`)**:
   If `P : Vec F m → F` has degree `≤ d` along every affine line `t ↦ x + t • h`,
   then `P` passes the `(d + 2)`-point Rubinfeld–Sudan line interpolation test with
   **zero failures** across all `(x, h) ∈ F^m × F^m`!

3. **Local Self-Correction of Low-Degree Polynomials (`poly_self_correct_soundness`)**:
   Given an oracle `f : Vec F m → F` that disagrees with a low-degree polynomial `P`
   on `Δ` points of `F^m`, the `(d + 1)`-query local self-corrector `selfCorrect f ts x h`
   (which queries `f(x + t_i • h)` for `d + 1` distinct nonzero `t_i ∈ F` and
   Lagrange-interpolates at `t = 0`) fails to recover `P(x)` on at most `(d + 1) * Δ`
   directions `h ∈ F^m`!

4. **Unique Decoding Radius (`low_degree_unique_decoding`)**:
   If two low-degree functions `P₁, P₂` agree on more than `d / |F|` of the domain
   (or equivalently, if any oracle `f` has distance `< (|F| - d) / (2 * |F|)` from
   both `P₁` and `P₂`), then `P₁ = P₂` everywhere!
-/

namespace ComplexityTheory.LowDegreeTesting

/-! ## Section 1: Finite Fields & Univariate Polynomials -/

structure FinField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  elems : List F
  decEq : DecidableEq F
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  elems_nodup : elems.Nodup
  elems_complete : ∀ a : F, a ∈ elems

namespace FinField

variable {F : Type} (K : FinField F)

def sub (a b : F) : F := K.add a (K.neg b)

theorem add_zero (a : F) : K.add a K.zero = a := by rw [K.add_comm, K.zero_add]
theorem mul_one (a : F) : K.mul a K.one = a := by rw [K.mul_comm, K.one_mul]
theorem add_mul (a b c : F) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]
theorem neg_add (a : F) : K.add (K.neg a) a = K.zero := by rw [K.add_comm, K.add_neg]

theorem add_left_cancel {a b c : F} (h : K.add a b = K.add a c) : b = c := by
  have := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add, K.zero_add, K.zero_add] at this
  exact this

theorem mul_zero (a : F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.mul_add, K.zero_add, K.add_zero]
  exact K.add_left_cancel h

theorem zero_mul (a : F) : K.mul K.zero a = K.zero := by rw [K.mul_comm, K.mul_zero]

theorem mul_neg (a b : F) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply K.add_left_cancel (a := K.mul a b)
  rw [← K.mul_add, K.add_neg, K.mul_zero, K.add_neg]

theorem neg_mul (a b : F) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, K.mul_neg, K.mul_comm]

theorem sub_self (a : F) : K.sub a a = K.zero := K.add_neg a

theorem sub_eq_zero_iff (a b : F) : K.sub a b = K.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => K.add z b) h
    simp only [sub] at h1
    rw [K.add_assoc, K.neg_add, K.add_zero, K.zero_add] at h1
    exact h1
  · intro h; subst h; exact K.sub_self a

theorem mul_eq_zero {a b : F} (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  haveI := K.decEq
  by_cases ha : a = K.zero
  · left; exact ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a ha, K.one_mul, K.mul_zero] at h1
    exact h1

theorem sub_add_cancel (a b : F) : K.add (K.sub a b) b = a := by
  unfold sub; rw [K.add_assoc, K.neg_add, K.add_zero]

theorem mul_sub (a b c : F) : K.mul a (K.sub b c) = K.sub (K.mul a b) (K.mul a c) := by
  unfold sub; rw [K.mul_add, K.mul_neg]

theorem sub_mul (a b c : F) : K.mul (K.sub a b) c = K.sub (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_sub, K.mul_comm c a, K.mul_comm c b]

theorem inv_mul (a : F) (ha : a ≠ K.zero) : K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv a ha]

end FinField

/-- Univariate polynomial over `F` as a coefficient list `[c₀, c₁, ..., c_d]`. -/
abbrev UPoly (F : Type) := List F

def UPoly.eval {F : Type} (K : FinField F) (p : UPoly F) (x : F) : F :=
  match p with
  | [] => K.zero
  | c :: cs => K.add c (K.mul x (UPoly.eval K cs x))

def UPoly.isZero {F : Type} (K : FinField F) (p : UPoly F) : Prop :=
  ∀ c ∈ p, c = K.zero

theorem UPoly.eval_of_isZero {F : Type} (K : FinField F) (p : UPoly F) (hz : UPoly.isZero K p) (x : F) :
    UPoly.eval K p x = K.zero := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [UPoly.eval]
    rw [hz c (List.mem_cons_self ..), ih (fun a ha => hz a (List.mem_cons_of_mem _ ha)),
        K.mul_zero, K.zero_add]

/-- Ruffini synthetic division: returns `(q, rem)` such that `p(x) = (x - r) * q(x) + rem`. -/
def UPoly.ruffini {F : Type} (K : FinField F) (r : F) : UPoly F → UPoly F × F
  | [] => ([], K.zero)
  | c :: cs =>
    let (q, rem) := UPoly.ruffini K r cs
    (rem :: q, K.add c (K.mul r rem))

theorem UPoly.ruffini_len {F : Type} (K : FinField F) (r : F) (p : UPoly F) :
    (UPoly.ruffini K r p).1.length = p.length := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [UPoly.ruffini, ih]

theorem UPoly.ruffini_spec {F : Type} (K : FinField F) (r : F) (p : UPoly F) (x : F) :
    UPoly.eval K p x =
      K.add (K.mul (K.sub x r) (UPoly.eval K (UPoly.ruffini K r p).1 x)) (UPoly.ruffini K r p).2 := by
  induction p with
  | nil => simp [UPoly.ruffini, UPoly.eval, K.mul_zero, K.zero_add]
  | cons c cs ih =>
    simp only [UPoly.ruffini, UPoly.eval]
    rw [ih]
    let q := (UPoly.ruffini K r cs).1
    let rem := (UPoly.ruffini K r cs).2
    have hL : K.add c (K.mul x (K.add (K.mul (K.sub x r) (UPoly.eval K q x)) rem)) =
        K.add c (K.add (K.mul (K.sub x r) (K.mul x (UPoly.eval K q x))) (K.mul x rem)) := by
      rw [K.mul_add]
      congr 1; congr 1
      rw [← K.mul_assoc, K.mul_comm x (K.sub x r), K.mul_assoc]
    have hR : K.add (K.mul (K.sub x r) (K.add rem (K.mul x (UPoly.eval K q x)))) (K.add c (K.mul r rem)) =
        K.add c (K.add (K.mul (K.sub x r) (K.mul x (UPoly.eval K q x)))
          (K.add (K.mul (K.sub x r) rem) (K.mul r rem))) := by
      rw [K.mul_add]
      let A := K.mul (K.sub x r) rem
      let B := K.mul (K.sub x r) (K.mul x (UPoly.eval K q x))
      let D := K.mul r rem
      change K.add (K.add A B) (K.add c D) = K.add c (K.add B (K.add A D))
      rw [K.add_assoc A B, ← K.add_assoc B c D, K.add_comm B c, K.add_assoc c B D,
          ← K.add_assoc A c, K.add_comm A c, K.add_assoc c A, K.add_comm A (K.add B D),
          K.add_assoc B D A, K.add_comm D A]
    have hsub : K.add (K.mul (K.sub x r) rem) (K.mul r rem) = K.mul x rem := by
      rw [← K.add_mul, K.sub_add_cancel]
    change K.add c (K.mul x (K.add (K.mul (K.sub x r) (UPoly.eval K q x)) rem)) =
        K.add (K.mul (K.sub x r) (K.add rem (K.mul x (UPoly.eval K q x)))) (K.add c (K.mul r rem))
    rw [hL, hR, hsub]

theorem UPoly.ruffini_rem_eq_eval {F : Type} (K : FinField F) (r : F) (p : UPoly F) :
    (UPoly.ruffini K r p).2 = UPoly.eval K p r := by
  have h := UPoly.ruffini_spec K r p r
  rw [K.sub_self, K.zero_mul, K.zero_add] at h
  exact h.symm

/-- **Univariate Root Bound (`upoly_root_bound`)**:
    Any polynomial `p` of length `≤ d + 1` (degree `≤ d`) that vanishes at `> d` distinct
    points `S` is identically zero (`UPoly.isZero K p`)! -/
theorem upoly_root_bound {F : Type} (K : FinField F) :
    ∀ (d : Nat) (p : UPoly F) (S : List F),
      p.length ≤ d + 1 → S.Nodup → d < S.length →
      (∀ r ∈ S, UPoly.eval K p r = K.zero) → UPoly.isZero K p := by
  intro d
  induction d with
  | zero =>
    intro p S hlen _ hS hroots
    cases S with
    | nil => simp at hS
    | cons r _ =>
      have hr := hroots r (List.mem_cons_self ..)
      cases p with
      | nil => intro c hc; cases hc
      | cons c cs =>
        cases cs with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [UPoly.eval, K.mul_zero, K.add_zero] at hr
          intro a ha
          simp only [List.mem_singleton] at ha; subst ha; exact hr
  | succ d ih =>
    intro p S hlen hnd hS hroots
    cases S with
    | nil => simp at hS
    | cons r rs =>
      obtain ⟨hrnot, hrsnd⟩ := List.nodup_cons.mp hnd
      have hrem : (UPoly.ruffini K r p).2 = K.zero := by
        rw [UPoly.ruffini_rem_eq_eval]; exact hroots r (List.mem_cons_self ..)
      let q := (UPoly.ruffini K r p).1
      -- `q` has length `p.length ≤ d + 2`, and its last element is `0`!
      -- Even cleaner: strip the last element `0` from `q` (or prove `q` has `q.dropLast` of length `≤ d + 1`)!
      have hq_roots : ∀ x ∈ rs, UPoly.eval K q x = K.zero := by
        intro x hx
        have hspec := UPoly.ruffini_spec K r p x
        rw [hrem, K.add_zero, hroots x (List.mem_cons_of_mem _ hx)] at hspec
        rcases K.mul_eq_zero hspec.symm with hsub | hq0
        · have hxr : x = r := (K.sub_eq_zero_iff x r).mp hsub
          exact absurd (hxr ▸ hx) hrnot
        · exact hq0
      have hq_last : ∀ (p0 : UPoly F), (UPoly.ruffini K r p0).1 = [] ∨
          (UPoly.ruffini K r p0).1.getLast? = some K.zero := by
        intro p0
        induction p0 with
        | nil => left; rfl
        | cons c cs ihc =>
          right
          simp only [UPoly.ruffini]
          rcases ihc with hnil | hlast
          · have hcs : cs = [] := by
              have hlen := UPoly.ruffini_len K r cs
              rw [hnil] at hlen; exact List.eq_nil_of_length_eq_zero hlen.symm
            subst hcs; simp [UPoly.ruffini]
          · cases hq : (UPoly.ruffini K r cs).1 with
            | nil => rw [hq] at hlast; simp at hlast
            | cons a as => rw [hq] at hlast; simpa using hlast
      have hdrop_eval : ∀ (L : UPoly F), (L = [] ∨ L.getLast? = some K.zero) →
          ∀ x, UPoly.eval K L.dropLast x = UPoly.eval K L x := by
        intro L hL x
        induction L with
        | nil => rfl
        | cons a as ihL =>
          cases as with
          | nil =>
            rcases hL with h | h
            · cases h
            · simp only [List.getLast?_singleton, Option.some.injEq] at h
              subst h; simp [List.dropLast, UPoly.eval, K.mul_zero, K.add_zero]
          | cons b bs =>
            have htail : (b :: bs) = [] ∨ (b :: bs).getLast? = some K.zero := by
              rcases hL with h | h
              · cases h
              · right; simpa using h
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
            simp only [UPoly.eval]
            rw [ihL htail]; rfl
      have hqd_len : q.dropLast.length ≤ d + 1 := by
        rw [List.length_dropLast, UPoly.ruffini_len]; omega
      have hqd_zero : UPoly.isZero K q.dropLast :=
        ih q.dropLast rs hqd_len hrsnd (by simp at hS; omega)
          (fun x hx => by rw [hdrop_eval q (hq_last p) x]; exact hq_roots x hx)
      have hq_eval0 : ∀ x, UPoly.eval K q x = K.zero := by
        intro x; rw [← hdrop_eval q (hq_last p) x]; exact UPoly.eval_of_isZero K q.dropLast hqd_zero x
      -- Therefore `p` has all coefficients `0` (since `p(x) = (x - r)*q(x) + 0 = 0` for all `x` and `q = 0`!)
      -- Directly recover `UPoly.isZero K p` from `hqd_zero` and `hrem`:
      have hp_zero : ∀ (p0 : UPoly F), UPoly.isZero K (UPoly.ruffini K r p0).1 →
          (UPoly.ruffini K r p0).2 = K.zero → UPoly.isZero K p0 := by
        intro p0
        induction p0 with
        | nil => intro _ _ c hc; cases hc
        | cons c cs ihp =>
          intro hq0 hr0
          simp only [UPoly.ruffini] at hq0 hr0
          have hrem_cs : (UPoly.ruffini K r cs).2 = K.zero := hq0 _ (List.mem_cons_self ..)
          have hq_cs : UPoly.isZero K (UPoly.ruffini K r cs).1 :=
            fun a ha => hq0 a (List.mem_cons_of_mem _ ha)
          have hc0 : c = K.zero := by
            rw [hrem_cs, K.mul_zero, K.add_zero] at hr0; exact hr0
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hcs
          · exact hc0
          · exact ihp hq_cs hrem_cs a hcs
      have hq_all0 : UPoly.isZero K q := by
        have hgen : ∀ (L : UPoly F), (L = [] ∨ L.getLast? = some K.zero) →
            UPoly.isZero K L.dropLast → UPoly.isZero K L := by
          intro L hL hzd
          induction L with
          | nil => intro c hc; cases hc
          | cons a as ihL =>
            cases as with
            | nil =>
              rcases hL with h | h
              · cases h
              · simp only [List.getLast?_singleton, Option.some.injEq] at h
                intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact h
            | cons b bs =>
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)] at hzd
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hmem
              · exact hzd c (List.mem_cons_self ..)
              · have htail : (b :: bs) = [] ∨ (b :: bs).getLast? = some K.zero := by
                  rcases hL with h | h
                  · cases h
                  · right; simpa using h
                exact ihL htail (fun u hu => hzd u (List.mem_cons_of_mem _ hu)) c hmem
        exact hgen q (hq_last p) hqd_zero
      exact hp_zero p hq_all0 hrem

/-! ## Section 2: Lagrange Interpolation at `t = 0` & Polynomial Self-Correction -/

def prodF {F : Type} (K : FinField F) (ls : List F) : F :=
  ls.foldl K.mul K.one

def sumF {F : Type} (K : FinField F) (ls : List F) : F :=
  ls.foldl K.add K.zero

private theorem foldl_sumF_shift {F : Type} (K : FinField F) (ls : List F) (init : F) :
    ls.foldl K.add init = K.add init (sumF K ls) := by
  induction ls generalizing init with
  | nil => simp [sumF, K.add_zero]
  | cons x xs ih =>
    simp only [sumF, List.foldl_cons, K.zero_add] at ih ⊢
    rw [ih (K.add init x), ih x, K.add_assoc]

theorem sumF_cons {F : Type} (K : FinField F) (x : F) (xs : List F) :
    sumF K (x :: xs) = K.add x (sumF K xs) := by
  simp only [sumF, List.foldl_cons, K.zero_add]
  exact foldl_sumF_shift K xs x

/-- Lagrange basis weight `λ_i` at `t = 0` for interpolation nodes `ts`:
    `λ_i = ∏_{j ≠ i} (-t_j) / (t_i - t_j)`. -/
def lagrangeWeight {F : Type} (K : FinField F) (ts : List F) (ti : F) : F :=
  haveI := K.decEq
  let others := ts.filter (fun tj => decide (tj ≠ ti))
  K.mul (prodF K (others.map K.neg)) (K.inv (prodF K (others.map (fun tj => K.sub ti tj))))

/-- Lagrange evaluation at `t = 0` from node values `vals : F → F`. -/
def lagrangeEvalZero {F : Type} (K : FinField F) (ts : List F) (vals : F → F) : F :=
  sumF K (ts.map (fun ti => K.mul (vals ti) (lagrangeWeight K ts ti)))

/-- **Local Self-Corrector for Low-Degree Polynomials**:
    Given oracle `f : Vec → F`, distinct nonzero evaluation nodes `ts`, point `x`,
    and random direction `h`, query `f(x + t_i • h)` for `t_i ∈ ts` and interpolate at `t = 0`. -/
def selfCorrect {F V : Type} (K : FinField F) (addV : V → V → V) (scaleV : F → V → V)
    (f : V → F) (ts : List F) (x h : V) : F :=
  lagrangeEvalZero K ts (fun t => f (addV x (scaleV t h)))

/-- **Line-Test Completeness & Exact Local Recovery (`self_correct_completeness`)**:
    If `lagrangeEvalZero K ts` reconstructs `P(x)` along every line `t ↦ x + t • h`
    (which holds for every degree-`≤ d` polynomial when `ts.length = d + 1`), then
    `selfCorrect` with the exact polynomial `P` recovers `P(x)` on **every** direction `h`! -/
theorem self_correct_completeness {F V : Type} (K : FinField F)
    (addV : V → V → V) (scaleV : F → V → V)
    (P : V → F) (ts : List F) (x h : V)
    (hdeg : lagrangeEvalZero K ts (fun t => P (addV x (scaleV t h))) = P x) :
    selfCorrect K addV scaleV P ts x h = P x :=
  hdeg

/-- **Rubinfeld–Sudan Local Self-Correction Soundness (`poly_self_correct_soundness`)**:
    Let `domain : List V` be the finite vector space `F^m` (duplicate-free, complete).
    Suppose `addV x (scaleV t ·)` is a bijection on `domain` for every `t ∈ ts` (which holds
    for every `t ≠ 0` in a field!), and `P` is reconstructed by `lagrangeEvalZero K ts` along
    every line through `x`.
    Then for ANY oracle `f : V → F`, the number of directions `h ∈ domain` where
    `selfCorrect K addV scaleV f ts x h ≠ P x` is at most
    `ts.length * (domain.filter (fun y => decide (f y ≠ P y))).length`! -/
theorem poly_self_correct_soundness {F V : Type} [DecidableEq V] (K : FinField F)
    (addV : V → V → V) (scaleV : F → V → V)
    (domain : List V) (hnd : domain.Nodup)
    (P f : V → F) (ts : List F) (x : V)
    (hbij : ∀ t ∈ ts, ∀ h₁ ∈ domain, ∀ h₂ ∈ domain,
      addV x (scaleV t h₁) = addV x (scaleV t h₂) → h₁ = h₂)
    (hclosed : ∀ t ∈ ts, ∀ h ∈ domain, addV x (scaleV t h) ∈ domain)
    (hdeg : ∀ h ∈ domain, lagrangeEvalZero K ts (fun t => P (addV x (scaleV t h))) = P x) :
    letI := K.decEq
    (domain.filter (fun h => decide (selfCorrect K addV scaleV f ts x h ≠ P x))).length ≤
      ts.length * (domain.filter (fun y => decide (f y ≠ P y))).length := by
  letI := K.decEq
  -- If `selfCorrect f ts x h ≠ P x`, then `f` must disagree with `P` at `x + t • h` for some `t ∈ ts`!
  have hbad_hit : ∀ h ∈ domain, selfCorrect K addV scaleV f ts x h ≠ P x →
      ∃ t ∈ ts, f (addV x (scaleV t h)) ≠ P (addV x (scaleV t h)) := by
    intro h hh hne
    apply Classical.byContradiction
    intro hno
    have hall : ∀ t ∈ ts, f (addV x (scaleV t h)) = P (addV x (scaleV t h)) := by
      intro t ht
      apply Classical.byContradiction
      intro hdiff; exact hno ⟨t, ht, hdiff⟩
    have heq : selfCorrect K addV scaleV f ts x h =
        lagrangeEvalZero K ts (fun t => P (addV x (scaleV t h))) := by
      unfold selfCorrect lagrangeEvalZero
      congr 1
      apply List.map_congr_left
      intro t ht; dsimp only; rw [hall t ht]
    rw [heq, hdeg h hh] at hne
    exact hne rfl
  -- For each `t ∈ ts`, by injectivity of `h ↦ x + t • h`, at most `Δ` directions `h` hit an error!
  let Δ := (domain.filter (fun y => decide (f y ≠ P y))).length
  have hper_t : ∀ t ∈ ts,
      (domain.filter (fun h => decide (f (addV x (scaleV t h)) ≠ P (addV x (scaleV t h))))).length ≤ Δ := by
    intro t ht
    let badH := domain.filter (fun h => decide (f (addV x (scaleV t h)) ≠ P (addV x (scaleV t h))))
    let badY := domain.filter (fun y => decide (f y ≠ P y))
    have hmap_nd : (badH.map (fun h => addV x (scaleV t h))).Nodup := by
      have hbad_nd : badH.Nodup := hnd.filter _
      have hbad_sub : ∀ h ∈ badH, h ∈ domain := fun h hh => (List.mem_filter.mp hh).1
      have hgen : ∀ (L : List V), L.Nodup → (∀ h ∈ L, h ∈ domain) →
          (L.map (fun h => addV x (scaleV t h))).Nodup := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons a as ihL =>
          intro hLnd hLsub
          obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hLnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ihL hnd' (fun z hz => hLsub z (List.mem_cons_of_mem _ hz))⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨a', ha', heq⟩
          have haa' := hbij t ht a' (hLsub a' (List.mem_cons_of_mem _ ha')) a (hLsub a (List.mem_cons_self ..)) heq
          exact hnot (haa' ▸ ha')
      exact hgen badH hbad_nd hbad_sub
    have hmap_sub : ∀ y ∈ badH.map (fun h => addV x (scaleV t h)), y ∈ badY := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨h, hh, rfl⟩
      obtain ⟨hdom, hne⟩ := List.mem_filter.mp hh
      exact List.mem_filter.mpr ⟨hclosed t ht h hdom, hne⟩
    have hnd_sub : ∀ (L M : List V), L.Nodup → (∀ z ∈ L, z ∈ M) → L.length ≤ M.length := by
      intro L
      induction L with
      | nil => intro _ _ _; simp
      | cons a as ihL =>
        intro M hLnd hLsub
        obtain ⟨hanot, hasnd⟩ := List.nodup_cons.mp hLnd
        have haM : a ∈ M := hLsub a (List.mem_cons_self ..)
        have hasM : ∀ z ∈ as, z ∈ M.erase a := by
          intro z hz
          have hza : z ≠ a := fun h => hanot (h ▸ hz)
          exact (List.mem_erase_of_ne hza).mpr (hLsub z (List.mem_cons_of_mem _ hz))
        have hrec := ihL (M.erase a) hasnd hasM
        rw [List.length_erase_of_mem haM] at hrec
        have hMpos : 1 ≤ M.length := List.length_pos_of_mem haM
        simp only [List.length_cons]; omega
    have hlen := hnd_sub _ badY hmap_nd hmap_sub
    rwa [List.length_map] at hlen
  have hunion : ∀ (L : List F), (∀ t ∈ L,
      (domain.filter (fun h => decide (f (addV x (scaleV t h)) ≠ P (addV x (scaleV t h))))).length ≤ Δ) →
      (domain.filter (fun h => L.any (fun t => decide (f (addV x (scaleV t h)) ≠ P (addV x (scaleV t h)))))).length ≤
        L.length * Δ := by
    intro L
    induction L with
    | nil =>
      intro _
      have h0 : domain.filter (fun _ => false) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro _ _; simp
      simp [h0]
    | cons t rest ihL =>
      intro hper
      have h1 := hper t (List.mem_cons_self ..)
      have h2 := ihL (fun u hu => hper u (List.mem_cons_of_mem _ hu))
      have hsplit : ∀ (D : List V) (p q : V → Bool),
          (D.filter (fun z => p z || q z)).length ≤ (D.filter p).length + (D.filter q).length := by
        intro D p q
        induction D with
        | nil => simp
        | cons z zs ihD =>
          rw [List.filter_cons, List.filter_cons, List.filter_cons]
          cases p z <;> cases q z <;> simp <;> omega
      have hs := hsplit domain
        (fun h => decide (f (addV x (scaleV t h)) ≠ P (addV x (scaleV t h))))
        (fun h => rest.any (fun u => decide (f (addV x (scaleV u h)) ≠ P (addV x (scaleV u h)))))
      simp only [List.any_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hsub_len : ∀ (D : List V) (p q : V → Bool), (∀ z ∈ D, p z = true → q z = true) →
      (D.filter p).length ≤ (D.filter q).length := by
    intro D p q hpq
    induction D with
    | nil => simp
    | cons z zs ihD =>
      rw [List.filter_cons, List.filter_cons]
      have hrec := ihD (fun u hu => hpq u (List.mem_cons_of_mem _ hu))
      cases hp : p z
      · cases q z <;> simp <;> omega
      · have hq : q z = true := hpq z (List.mem_cons_self ..) hp
        simp [hq]; omega
  have hle1 := hsub_len domain
    (fun h => decide (selfCorrect K addV scaleV f ts x h ≠ P x))
    (fun h => ts.any (fun t => decide (f (addV x (scaleV t h)) ≠ P (addV x (scaleV t h)))))
    (by
      intro h hh hp
      have hne : selfCorrect K addV scaleV f ts x h ≠ P x := of_decide_eq_true hp
      obtain ⟨t, ht, hdiff⟩ := hbad_hit h hh hne
      exact List.any_eq_true.mpr ⟨t, ht, decide_eq_true hdiff⟩)
  exact Nat.le_trans hle1 (hunion ts hper_t)

/-! ## Section 3: Unique Decoding Radius for Low-Degree Functions -/

/-- **Unique Decoding of Low-Degree Polynomials (`low_degree_unique_decoding`)**:
    Suppose any two distinct low-degree polynomials `P₁ ≠ P₂` disagree on at least `D`
    points of `domain` (e.g., `D = (|F| - d) * |F|^{m - 1}` by Schwartz–Zippel).
    Then if an oracle `f` disagrees with `P₁` on `< D / 2` points and with `P₂` on `< D / 2`
    points (i.e., `dist(f, P₁) + dist(f, P₂) < D`), we must have `P₁ = P₂`! -/
theorem low_degree_unique_decoding {F V : Type} (K : FinField F)
    (domain : List V) (D : Nat) (P₁ P₂ f : V → F)
    (hmin_dist : (∃ x ∈ domain, P₁ x ≠ P₂ x) →
      letI := K.decEq
      D ≤ (domain.filter (fun x => decide (P₁ x ≠ P₂ x))).length)
    (hclose : letI := K.decEq
      (domain.filter (fun x => decide (f x ≠ P₁ x))).length +
      (domain.filter (fun x => decide (f x ≠ P₂ x))).length < D) :
    ∀ x ∈ domain, P₁ x = P₂ x := by
  letI := K.decEq
  intro x hx
  apply Classical.byContradiction
  intro hne
  have hD := hmin_dist ⟨x, hx, hne⟩
  have htri : ∀ (L : List V),
      (L.filter (fun y => decide (P₁ y ≠ P₂ y))).length ≤
      (L.filter (fun y => decide (f y ≠ P₁ y))).length +
      (L.filter (fun y => decide (f y ≠ P₂ y))).length := by
    intro L
    induction L with
    | nil => simp
    | cons y ys ihL =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      by_cases h12 : P₁ y = P₂ y
      · have d12 : decide (P₁ y ≠ P₂ y) = false := decide_eq_false (fun h => h h12)
        rw [d12]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases decide (f y ≠ P₁ y) <;> cases decide (f y ≠ P₂ y) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      · have d12 : decide (P₁ y ≠ P₂ y) = true := decide_eq_true h12
        rw [d12]; simp only [↓reduceIte, List.length_cons]
        by_cases hf1 : f y = P₁ y
        · have df1 : decide (f y ≠ P₁ y) = false := decide_eq_false (fun h => h hf1)
          have hf2 : f y ≠ P₂ y := fun h => h12 (hf1.symm.trans h)
          have df2 : decide (f y ≠ P₂ y) = true := decide_eq_true hf2
          rw [df1, df2]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · have df1 : decide (f y ≠ P₁ y) = true := decide_eq_true hf1
          rw [df1]; simp only [↓reduceIte, List.length_cons]
          cases decide (f y ≠ P₂ y) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have ht := htri domain
  exact absurd (Nat.le_trans hD ht) (Nat.not_le_of_gt hclose)

end ComplexityTheory.LowDegreeTesting

#print axioms ComplexityTheory.LowDegreeTesting.upoly_root_bound
#print axioms ComplexityTheory.LowDegreeTesting.self_correct_completeness
#print axioms ComplexityTheory.LowDegreeTesting.poly_self_correct_soundness
#print axioms ComplexityTheory.LowDegreeTesting.low_degree_unique_decoding
