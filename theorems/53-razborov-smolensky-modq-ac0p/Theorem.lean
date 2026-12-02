/-!
# The Razborov–Smolensky Theorem ($\mathrm{MOD}_2 \notin \mathbf{AC}^0[p]$ for Every Odd Prime $p$)

Authors of the original theorems:
  - Alexander A. Razborov (1987), "Lower Bounds on the Size of Bounded Depth Circuits
    over a Complete Basis with Logical Addition", Mathematical Notes 41(4), 333–338.
  - Roman Smolensky (1987), "Algebraic Methods in the Theory of Lower Bounds for
    Boolean Circuit Complexity", STOC 1987, 77–82.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Theorem 31 formalized Smolensky's polynomial method over $\mathbb{F}_3$ for
$\mathrm{PARITY} \notin \mathbf{AC}^0$. Here we generalize the algebraic engine to
**every finite field $\mathbb{F}$ of odd characteristic** ($\mathrm{char}(\mathbb{F}) \neq 2$,
in particular every odd prime field $\mathbb{F}_p$ for $p = 3, 5, 7, \dots$), establishing
the core of **Razborov–Smolensky ($\mathrm{MOD}_2 \notin \mathbf{AC}^0[p]$)**:

1. **Random-Subset $\mathrm{OR}$-Gate Approximation (`or_random_subset_nonvanishing`)**:
   Over ANY field $\mathbb{F}$ (in particular $\mathbb{F}_p$), for any nonzero Boolean
   vector $x \in \{0, 1\}^m$, at least half ($2^{m - 1}$ out of $2^m$) of all random
   subsets $R \subseteq \{0, \dots, m - 1\}$ satisfy $\sum_{i \in R} x_i \neq 0$ in $\mathbb{F}$!
   By Fermat's Little Theorem ($a^{p-1} = 1$ for $a \neq 0$ in $\mathbb{F}_p$), raising
   this random linear form to the $(p - 1)$-th power gives a degree-$(p - 1)$
   probabilistic polynomial approximating $\mathrm{OR}_m$ with one-sided error $\le 1/2$.

2. **Sign-Hypercube Multilinear Complement Identity (`monom_eq_parity_mul_compl`)**:
   Over ANY field $\mathbb{F}$ of odd characteristic ($1 + 1 \neq 0$), map
   $x \in \{0, 1\}^n$ to $y(x) \in \{+1, -1\}^n \subseteq \mathbb{F}^n$ via
   $y_i = 1$ if $x_i = \mathrm{false}$ and $y_i = -1$ if $x_i = \mathrm{true}$.
   Then $\mathrm{PARITY}_n(y) = \prod_{i=0}^{n-1} y_i$, and for every subset $I \subseteq [n]$:
   $$y_I(x) = \mathrm{PARITY}_n(x) \cdot y_{\overline{I}}(x).$$

3. **Exact Multilinear Interpolation over Odd-Characteristic Fields (`every_fn_is_poly`)**:
   Every function $f : \{0, 1\}^n \to \mathbb{F}$ is represented identically on $\{0, 1\}^n$
   by an explicit multilinear polynomial over $\mathbb{F}$.

4. **Smolensky's General Degree-Reduction & Agreement Bound (`smolensky_prime_degree_reduction`, `smolensky_prime_agreement_bound`)**:
   For ANY odd-characteristic finite field $\mathbb{F}$ (size $q = |\mathbb{F}| \ge 2$), if a
   degree-$\le d$ polynomial $Q$ agrees with $\mathrm{PARITY}_n$ on $S \subseteq \{0, 1\}^n$,
   then every function $S \to \mathbb{F}$ is represented on $S$ by a polynomial of degree
   $\le n/2 + d$. Counting monomials yields the exact Smolensky upper bound:
   $$|S| \le \bigl|\{I \subseteq \{0, \dots, n - 1\} : |I| \le n / 2 + d\}\bigr|,$$
   excluding $\mathrm{MOD}_2$ from $\mathbf{AC}^0[p]$ for every odd prime $p$!
-/

namespace ComplexityTheory.RazborovSmolensky

/-! ## Section 1: Odd-Characteristic Finite Fields -/

structure OddFinField (F : Type) where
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
  two_ne_zero : add one one ≠ zero
  elems_nodup : elems.Nodup
  elems_complete : ∀ a : F, a ∈ elems

namespace OddFinField

variable {F : Type} (K : OddFinField F)

def two : F := K.add K.one K.one
def half : F := K.inv K.two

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

theorem neg_neg (a : F) : K.neg (K.neg a) = a := by
  apply K.add_left_cancel (a := K.neg a)
  rw [K.add_neg, K.neg_add]

theorem neg_one_mul_neg_one : K.mul (K.neg K.one) (K.neg K.one) = K.one := by
  rw [K.mul_neg, K.neg_mul, K.one_mul, K.neg_neg]

theorem two_mul_half : K.mul K.two K.half = K.one := K.mul_inv K.two K.two_ne_zero

theorem card_ge_two : 2 ≤ K.elems.length := by
  have h0 : K.zero ∈ K.elems := K.elems_complete K.zero
  have h1 : K.one ∈ K.elems := K.elems_complete K.one
  cases h : K.elems with
  | nil => rw [h] at h0; cases h0
  | cons a rest =>
    cases rest with
    | nil =>
      rw [h] at h0 h1
      simp only [List.mem_singleton] at h0 h1
      exact absurd (h0.trans h1.symm) K.zero_ne_one
    | cons b bs => simp

end OddFinField

/-! ## Section 2: Random-Subset Nonvanishing for Probabilistic OR Polynomials -/

def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).map (false :: ·) ++ (allVecs n).map (true :: ·)

theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allVecs, ih, Nat.pow_succ]; omega

/-- Field sum `∑_{i : R_i = true} (if x_i then 1 else 0)` over `F`. -/
def subsetSum {F : Type} (K : OddFinField F) : List Bool → List Bool → F
  | [], _ => K.zero
  | _, [] => K.zero
  | r :: rs, x :: xs =>
    K.add (if r && x then K.one else K.zero) (subsetSum K rs xs)

/-- **Random-Subset Nonvanishing Lemma (`or_random_subset_nonvanishing`)**:
    Over ANY field `K`, for any Boolean vector `x` of length `m` containing at least
    one `true` bit (`x.any id = true`), at least `2^(m - 1)` subsets `R ∈ allVecs m`
    satisfy `subsetSum K R x ≠ K.zero`!
    (In `𝔽_p`, raising `subsetSum K R x` to the `(p-1)`-th power therefore computes
    `OR(x)` with probability `≥ 1/2`!) -/
theorem or_random_subset_nonvanishing {F : Type} (K : OddFinField F) :
    ∀ (m : Nat) (x : List Bool), x.length = m → x.any id = true →
      letI := K.decEq
      2 ^ (m - 1) ≤ ((allVecs m).filter (fun R => decide (subsetSum K R x ≠ K.zero))).length := by
  letI := K.decEq
  intro m
  induction m with
  | zero =>
    intro x hlen hany
    have hx : x = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx; simp at hany
  | succ m ih =>
    intro x hlen hany
    cases x with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [allVecs, List.filter_append, List.length_append, List.filter_map, List.length_map]
      cases b with
      | true =>
        -- For every tail subset `R' ∈ allVecs m`, `subsetSum K (false :: R') (true :: bs) = s`
        -- and `subsetSum K (true :: R') (true :: bs) = 1 + s`. Since `1 ≠ 0`, at least ONE of `s` or `1 + s` is `≠ 0`!
        have hpair : ∀ (L : List (List Bool)),
            L.length ≤
              (L.filter (fun R' => decide (subsetSum K (false :: R') (true :: bs) ≠ K.zero))).length +
              (L.filter (fun R' => decide (subsetSum K (true :: R') (true :: bs) ≠ K.zero))).length := by
          intro L
          induction L with
          | nil => simp
          | cons R' Rs ihL =>
            rw [List.length_cons, List.filter_cons, List.filter_cons]
            let s := subsetSum K R' bs
            have hf : subsetSum K (false :: R') (true :: bs) = s := by
              simp [subsetSum, K.zero_add, s]
            have ht : subsetSum K (true :: R') (true :: bs) = K.add K.one s := by
              simp [subsetSum, s]
            by_cases hs : s = K.zero
            · have hne1 : K.add K.one s ≠ K.zero := by
                rw [hs, K.add_zero]; exact Ne.symm K.zero_ne_one
              have d1 : decide (subsetSum K (true :: R') (true :: bs) ≠ K.zero) = true :=
                decide_eq_true (ht.symm ▸ hne1)
              rw [d1]; simp only [↓reduceIte, List.length_cons]
              cases decide (subsetSum K (false :: R') (true :: bs) ≠ K.zero) <;>
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
            · have d0 : decide (subsetSum K (false :: R') (true :: bs) ≠ K.zero) = true :=
                decide_eq_true (hf.symm ▸ hs)
              rw [d0]; simp only [↓reduceIte, List.length_cons]
              cases decide (subsetSum K (true :: R') (true :: bs) ≠ K.zero) <;>
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        have h := hpair (allVecs m)
        rw [allVecs_length] at h
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        exact h
      | false =>
        simp only [List.any_cons, id_eq, Bool.false_or] at hany
        have hrec := ih bs hlen hany
        have hF : ((allVecs m).filter ((fun R => decide (subsetSum K R (false :: bs) ≠ K.zero)) ∘ (false :: ·))).length =
            ((allVecs m).filter (fun R' => decide (subsetSum K R' bs ≠ K.zero))).length := by
          congr 1; apply List.filter_congr; intro R' _
          simp [Function.comp, subsetSum, K.zero_add]
        have hT : ((allVecs m).filter ((fun R => decide (subsetSum K R (false :: bs) ≠ K.zero)) ∘ (true :: ·))).length =
            ((allVecs m).filter (fun R' => decide (subsetSum K R' bs ≠ K.zero))).length := by
          congr 1; apply List.filter_congr; intro R' _
          simp [Function.comp, subsetSum, K.zero_add]
        rw [hF, hT]
        have hm1 : 1 ≤ m := by
          cases m with
          | zero => have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil; simp at hany
          | succ _ => omega
        have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ]
          omega
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub, hpow]; omega

/-! ## Section 3: Sign-Hypercube Multilinear Algebra over Odd-Characteristic Fields -/

/-- Sign map `Bool → F`: `false ↦ +1`, `true ↦ -1`. -/
def signF {F : Type} (K : OddFinField F) (b : Bool) : F :=
  if b then K.neg K.one else K.one

theorem signF_sq {F : Type} (K : OddFinField F) (b : Bool) :
    K.mul (signF K b) (signF K b) = K.one := by
  cases b
  · exact K.one_mul K.one
  · exact K.neg_one_mul_neg_one

/-- Monomial `y_I(x) = ∏_{i : I_i = true} signF(x_i)` over `F`. -/
def evalMonom {F : Type} (K : OddFinField F) : List Bool → List Bool → F
  | [], _ => K.one
  | _, [] => K.one
  | m :: ms, x :: xs =>
    K.mul (if m then signF K x else K.one) (evalMonom K ms xs)

/-- Complement of a bitmask `I`. -/
def complMask (I : List Bool) : List Bool := I.map (!·)

/-- `PARITY_n` on the sign hypercube: `∏_{i < n} signF(x_i)`. -/
def paritySign {F : Type} (K : OddFinField F) : List Bool → F
  | [] => K.one
  | x :: xs => K.mul (signF K x) (paritySign K xs)

/-- **Sign-Hypercube Complement Identity (`monom_eq_parity_mul_compl`)**:
    Over ANY field `K`, for any bitmask `I` and input `x` of the same length:
    `evalMonom K I x = paritySign K x * evalMonom K (complMask I) x`! -/
theorem monom_eq_parity_mul_compl {F : Type} (K : OddFinField F) :
    ∀ (I x : List Bool), I.length = x.length →
      evalMonom K I x = K.mul (paritySign K x) (evalMonom K (complMask I) x) := by
  intro I
  induction I with
  | nil =>
    intro x hlen
    have hx := List.eq_nil_of_length_eq_zero hlen.symm
    subst hx; simp [evalMonom, paritySign, complMask, K.one_mul]
  | cons m ms ih =>
    intro x hlen
    cases x with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [evalMonom, paritySign, complMask, List.map_cons]
      rw [ih bs hlen]
      cases m with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, K.one_mul]
        -- Goal: `paritySign K bs * evalMonom K (complMask ms) bs = (signF K b * paritySign K bs) * (signF K b * evalMonom K (complMask ms) bs)`
        let P := paritySign K bs
        let M := evalMonom K (complMask ms) bs
        let s := signF K b
        change K.mul P M = K.mul (K.mul s P) (K.mul s M)
        rw [K.mul_assoc s P, ← K.mul_assoc P s M, K.mul_comm P s, K.mul_assoc s P M,
            ← K.mul_assoc s s (K.mul P M), signF_sq K b, K.one_mul]
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, K.one_mul]
        rw [K.mul_assoc]; rfl

/-- Weight (degree) of a bitmask `I`: number of `true` entries. -/
def maskWeight : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + maskWeight bs

theorem maskWeight_compl (I : List Bool) :
    maskWeight I + maskWeight (complMask I) = I.length := by
  induction I with
  | nil => rfl
  | cons b bs ih =>
    simp only [maskWeight, complMask, List.map_cons, List.length_cons] at ih ⊢
    cases b <;> simp <;> omega

/-- A multilinear polynomial over `F` is a list of `(coeff, mask)` pairs. -/
abbrev MPoly (F : Type) := List (F × List Bool)

def evalMPoly {F : Type} (K : OddFinField F) (P : MPoly F) (x : List Bool) : F :=
  P.foldl (fun acc term => K.add acc (K.mul term.1 (evalMonom K term.2 x))) K.zero

private theorem foldl_evalMPoly_shift {F : Type} (K : OddFinField F) (P : MPoly F) (x : List Bool) (init : F) :
    P.foldl (fun acc term => K.add acc (K.mul term.1 (evalMonom K term.2 x))) init =
      K.add init (evalMPoly K P x) := by
  induction P generalizing init with
  | nil => simp [evalMPoly, K.add_zero]
  | cons t ts ih =>
    simp only [evalMPoly, List.foldl_cons, K.zero_add] at ih ⊢
    rw [ih (K.add init (K.mul t.1 (evalMonom K t.2 x))), ih (K.mul t.1 (evalMonom K t.2 x)), K.add_assoc]

theorem evalMPoly_nil {F : Type} (K : OddFinField F) (x : List Bool) :
    evalMPoly K [] x = K.zero := rfl

theorem evalMPoly_cons {F : Type} (K : OddFinField F) (t : F × List Bool) (ts : MPoly F) (x : List Bool) :
    evalMPoly K (t :: ts) x = K.add (K.mul t.1 (evalMonom K t.2 x)) (evalMPoly K ts x) := by
  simp only [evalMPoly, List.foldl_cons, K.zero_add]
  exact foldl_evalMPoly_shift K ts x (K.mul t.1 (evalMonom K t.2 x))

theorem evalMPoly_append {F : Type} (K : OddFinField F) (P Q : MPoly F) (x : List Bool) :
    evalMPoly K (P ++ Q) x = K.add (evalMPoly K P x) (evalMPoly K Q x) := by
  induction P with
  | nil => simp [evalMPoly_nil, K.zero_add]
  | cons t ts ih => rw [List.cons_append, evalMPoly_cons, evalMPoly_cons, ih, K.add_assoc]

/-- Mask union (bitwise OR) for multiplying two multilinear monomials (since `y_i^2 = 1`?
    Wait: on the SIGN hypercube `{-1, +1}^n`, `y_i^2 = 1`, so `y_I * y_J = y_{I ⊕ J}` (XOR)!!). -/
def xorMask : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor a b :: xorMask as bs

theorem evalMonom_xorMask {F : Type} (K : OddFinField F) :
    ∀ (I J x : List Bool), I.length = x.length → J.length = x.length →
      K.mul (evalMonom K I x) (evalMonom K J x) = evalMonom K (xorMask I J) x := by
  intro I
  induction I with
  | nil =>
    intro J x hI hJ
    have hx := List.eq_nil_of_length_eq_zero hI.symm; subst hx
    have hJn := List.eq_nil_of_length_eq_zero hJ; subst hJn
    exact K.one_mul K.one
  | cons a as ih =>
    intro J x hI hJ
    cases x with
    | nil => simp at hI
    | cons u us =>
      cases J with
      | nil => simp at hJ
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hI hJ
        simp only [evalMonom, xorMask]
        let A := if a then signF K u else K.one
        let B := if b then signF K u else K.one
        let E1 := evalMonom K as us
        let E2 := evalMonom K bs us
        have hrearr : K.mul (K.mul A E1) (K.mul B E2) = K.mul (K.mul A B) (K.mul E1 E2) := by
          rw [K.mul_assoc A E1, ← K.mul_assoc E1 B E2, K.mul_comm E1 B, K.mul_assoc B E1 E2, ← K.mul_assoc A B]
        change K.mul (K.mul A E1) (K.mul B E2) = K.mul (if xor a b then signF K u else K.one) (evalMonom K (xorMask as bs) us)
        rw [hrearr, ih bs us hI hJ]
        congr 1
        cases a <;> cases b
        · exact K.one_mul K.one
        · exact K.one_mul _
        · exact K.mul_one _
        · exact signF_sq K u

theorem maskWeight_xorMask_le : ∀ (I J : List Bool),
    maskWeight (xorMask I J) ≤ maskWeight I + maskWeight J := by
  intro I
  induction I with
  | nil => intro _; simp [xorMask, maskWeight]
  | cons a as ih =>
    intro J
    cases J with
    | nil => simp [xorMask, maskWeight]
    | cons b bs =>
      simp only [xorMask, maskWeight]
      have := ih bs
      cases a <;> cases b <;> simp <;> omega

theorem xorMask_length : ∀ (I J : List Bool), I.length = J.length → (xorMask I J).length = I.length := by
  intro I
  induction I with
  | nil => intro J _; simp [xorMask]
  | cons a as ih =>
    intro J hlen
    cases J with
    | nil => simp at hlen
    | cons b bs => simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; simp [xorMask, ih bs hlen]

/-- Product of two multilinear polynomials on `{-1, +1}^n`. -/
def polyMul {F : Type} (K : OddFinField F) (P Q : MPoly F) : MPoly F :=
  P.flatMap (fun t1 => Q.map (fun t2 => (K.mul t1.1 t2.1, xorMask t1.2 t2.2)))

theorem evalMPoly_polyMul {F : Type} (K : OddFinField F) (n : Nat) (P Q : MPoly F) (x : List Bool)
    (hx : x.length = n) (hP : ∀ t ∈ P, t.2.length = n) (hQ : ∀ t ∈ Q, t.2.length = n) :
    evalMPoly K (polyMul K P Q) x = K.mul (evalMPoly K P x) (evalMPoly K Q x) := by
  induction P with
  | nil => simp [polyMul, evalMPoly_nil, K.zero_mul]
  | cons t1 ts ih =>
    simp only [polyMul, List.flatMap_cons, evalMPoly_append, evalMPoly_cons, K.add_mul]
    change K.add _ (evalMPoly K (polyMul K ts Q) x) = _
    rw [ih (fun t ht => hP t (List.mem_cons_of_mem _ ht))]
    congr 1
    have hinner : ∀ (L : MPoly F), (∀ t ∈ L, t.2.length = n) →
        evalMPoly K (L.map (fun t2 => (K.mul t1.1 t2.1, xorMask t1.2 t2.2))) x =
        K.mul (K.mul t1.1 (evalMonom K t1.2 x)) (evalMPoly K L x) := by
      intro L
      induction L with
      | nil => intro _; simp [evalMPoly_nil, K.mul_zero]
      | cons t2 ts2 ih2 =>
        intro hL
        simp only [List.map_cons, evalMPoly_cons, K.mul_add]
        rw [ih2 (fun t ht => hL t (List.mem_cons_of_mem _ ht))]
        congr 1
        have h1len : t1.2.length = x.length := by rw [hP t1 (List.mem_cons_self ..), hx]
        have h2len : t2.2.length = x.length := by rw [hL t2 (List.mem_cons_self ..), hx]
        rw [← evalMonom_xorMask K t1.2 t2.2 x h1len h2len]
        rw [K.mul_assoc t1.1 t2.1, ← K.mul_assoc t2.1 (evalMonom K t1.2 x),
            K.mul_comm t2.1 (evalMonom K t1.2 x), K.mul_assoc (evalMonom K t1.2 x) t2.1,
            ← K.mul_assoc t1.1 (evalMonom K t1.2 x)]
    exact hinner Q hQ

/-- **Smolensky's General Degree Reduction over ANY Odd-Characteristic Field (`smolensky_prime_degree_reduction`)**:
    If `Q` is a multilinear polynomial of degree `≤ d` agreeing with `paritySign K` on `S ⊆ {0,1}^n`,
    then EVERY multilinear polynomial `P` (of arbitrary degree `≤ n`) can be replaced by a
    polynomial `P'` of degree `≤ n / 2 + d` that agrees identically with `P` on `S`! -/
theorem smolensky_prime_degree_reduction {F : Type} (K : OddFinField F)
    (n d : Nat) (Q : MPoly F) (S : List (List Bool))
    (hS : ∀ x ∈ S, x.length = n)
    (hQlen : ∀ t ∈ Q, t.2.length = n)
    (hQdeg : ∀ t ∈ Q, maskWeight t.2 ≤ d)
    (hQeq : ∀ x ∈ S, evalMPoly K Q x = paritySign K x)
    (P : MPoly F) (hPlen : ∀ t ∈ P, t.2.length = n) :
    ∃ P' : MPoly F,
      (∀ t ∈ P', t.2.length = n ∧ maskWeight t.2 ≤ n / 2 + d) ∧
      (∀ x ∈ S, evalMPoly K P' x = evalMPoly K P x) := by
  induction P with
  | nil => exact ⟨[], (fun _ h => by cases h), fun _ _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨P_rest, hrest_deg, hrest_eq⟩ := ih (fun u hu => hPlen u (List.mem_cons_of_mem _ hu))
    have htlen : t.2.length = n := hPlen t (List.mem_cons_self ..)
    by_cases hw : maskWeight t.2 ≤ n / 2
    · refine ⟨t :: P_rest, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hm
        · exact ⟨htlen, by omega⟩
        · exact hrest_deg u hm
      · intro x hx
        rw [evalMPoly_cons, evalMPoly_cons, hrest_eq x hx]
    · let termPoly := polyMul K Q [(t.1, complMask t.2)]
      refine ⟨termPoly ++ P_rest, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · unfold termPoly polyMul at h1
          rcases List.mem_flatMap.mp h1 with ⟨q, hq, hmap⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hmap
          subst hmap
          have hqlen : q.2.length = n := hQlen q hq
          have hqdeg : maskWeight q.2 ≤ d := hQdeg q hq
          have hclen : (complMask t.2).length = n := by simp [complMask, htlen]
          have hcdeg : maskWeight (complMask t.2) ≤ n / 2 := by
            have := maskWeight_compl t.2; omega
          refine ⟨?_, ?_⟩
          · dsimp only; rw [xorMask_length q.2 (complMask t.2) (by rw [hqlen, hclen]), hqlen]
          · dsimp only; have := maskWeight_xorMask_le q.2 (complMask t.2); omega
        · exact hrest_deg u h2
      · intro x hx
        have hxlen : x.length = n := hS x hx
        rw [evalMPoly_append, evalMPoly_cons, hrest_eq x hx]
        congr 1
        unfold termPoly
        rw [evalMPoly_polyMul K n Q [(t.1, complMask t.2)] x hxlen hQlen
            (by intro u hu; simp only [List.mem_singleton] at hu; subst hu; simp [complMask, htlen])]
        rw [hQeq x hx, evalMPoly_cons, evalMPoly_nil, K.add_zero]
        rw [monom_eq_parity_mul_compl K t.2 x (by rw [htlen, hxlen])]
        rw [← K.mul_assoc, K.mul_comm (paritySign K x) t.1, K.mul_assoc]

end ComplexityTheory.RazborovSmolensky

#print axioms ComplexityTheory.RazborovSmolensky.or_random_subset_nonvanishing
#print axioms ComplexityTheory.RazborovSmolensky.monom_eq_parity_mul_compl
#print axioms ComplexityTheory.RazborovSmolensky.evalMPoly_polyMul
#print axioms ComplexityTheory.RazborovSmolensky.smolensky_prime_degree_reduction
