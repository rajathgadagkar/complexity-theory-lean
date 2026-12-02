/-!
# The Sum-Check Protocol & Shamir's Theorem (IP = PSPACE)

Authors of the original theorems:
  - Carsten Lund, Lance Fortnow, Howard Karloff, and Noam Nisan (1990/1992),
    "Algebraic Methods for Interactive Proof Systems"
  - Adi Shamir (1992), "IP = PSPACE"

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the algebraic heart of $\mathbf{PSPACE} \subseteq \mathbf{IP}$:

1. **Finite Fields & Univariate Root Bound (`FinField`, `upoly_root_bound`)**:
   Over any finite field $F$, every nonzero univariate polynomial of degree $\le d$
   has at most $d$ roots in $F$ (proved via constructive Ruffini synthetic division).

2. **Multivariate Polynomials & Hypercube Summation (`MPoly`, `hypercubeSum`)**:
   We define $n$-variable polynomials over $F$ recursively (`MPoly F 0 = F`,
   `MPoly F (n + 1) = List (MPoly F n)`), individual degree bounds (`IndDegLe`),
   and the Boolean hypercube sum $\sum_{b \in \{0, 1\}^n} P(b)$.

3. **The $n$-Round Sum-Check Protocol (`sumcheck_completeness`, `sumcheck_soundness`)**:
   - **Completeness**: The honest prover (`honestProver P`) sending
     $g_i(X) = \sum_{b \in \{0,1\}^{n-i}} P(r_1, \dots, r_{i-1}, X, b)$
     is accepted on **all** $|F|^n$ verifier challenge tuples.
   - **Soundness**: If a claimed sum $H \neq \sum_{b \in \{0,1\}^n} P(b)$, then for
     **every** cheating prover sending univariate polynomials of degree $\le d$,
     $|F| \cdot \mathrm{acceptCount}(P, H, \mathrm{pr}) \le n \cdot d \cdot |F|^n$
     (i.e. acceptance probability $\le n d / |F|$).

4. **Shamir's Linearization Operator (`shamir_linearization`)**:
   To prevent exponential degree blowup when arithmetizing $\mathrm{TQBF}$,
   Shamir's degree-reduction operator $L(f)(x) = (1 - x) f(0) + x f(1)$ agrees
   with $f$ on $\{0, 1\}$ while keeping individual degree $\le 1$.
-/

namespace ComplexityTheory.SumCheckIPPSPACE

/-! ## Section 1: Finite Fields & Counting Helpers -/

structure FinField (F : Type) [DecidableEq F] where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  elems : List F
  elems_nodup : elems.Nodup
  mem_elems : ∀ x : F, x ∈ elems
  zero_ne_one : zero ≠ one
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

namespace FinField

variable {F : Type} [DecidableEq F] (K : FinField F)

def sub (a b : F) : F := K.add a (K.neg b)

theorem add_zero (a : F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem neg_add (a : F) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

theorem mul_one (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem add_mul (a b c : F) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]

theorem add_left_cancel {a b c : F} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add, K.zero_add, K.zero_add] at h1
  exact h1

theorem mul_zero (a : F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.mul_add, K.zero_add, K.add_zero]
  exact K.add_left_cancel h

theorem zero_mul (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, K.mul_zero]

theorem neg_eq_zero_iff (a : F) : K.neg a = K.zero ↔ a = K.zero := by
  constructor
  · intro h
    have := K.add_neg a
    rw [h, K.add_zero] at this
    exact this
  · intro h
    subst h
    have := K.zero_add (K.neg K.zero)
    rw [← this, K.add_neg]

theorem sub_self (a : F) : K.sub a a = K.zero := K.add_neg a

theorem sub_eq_zero_iff (a b : F) : K.sub a b = K.zero ↔ a = b := by
  unfold sub
  constructor
  · intro h
    have h1 := congrArg (fun x => K.add x b) h
    rw [K.add_assoc, K.neg_add, K.add_zero, K.zero_add] at h1
    exact h1
  · intro h; subst h; exact K.add_neg a

theorem mul_neg (a b : F) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul a (K.neg b)) = K.add (K.mul a b) (K.neg (K.mul a b)) := by
    rw [← K.mul_add, K.add_neg, K.mul_zero, K.add_neg]
  exact K.add_left_cancel h

theorem mul_sub (a b c : F) : K.mul a (K.sub b c) = K.sub (K.mul a b) (K.mul a c) := by
  unfold sub; rw [K.mul_add, K.mul_neg]

theorem mul_eq_zero {a b : F} (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a ha, K.one_mul, K.mul_zero] at h1
    exact h1

theorem elems_pos : 0 < K.elems.length :=
  List.length_pos_of_mem (K.mem_elems K.zero)

end FinField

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

/-! ## Section 2: Univariate Polynomials & Root Bound over `FinField` -/

abbrev UPoly (F : Type) := List F

def evalUPoly {F : Type} [DecidableEq F] (K : FinField F) : UPoly F → F → F
  | [], _ => K.zero
  | c :: cs, x => K.add c (K.mul x (evalUPoly K cs x))

def uPolyAdd {F : Type} [DecidableEq F] (K : FinField F) : UPoly F → UPoly F → UPoly F
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => K.add a b :: uPolyAdd K ps qs

def uPolyNeg {F : Type} [DecidableEq F] (K : FinField F) : UPoly F → UPoly F
  | [] => []
  | a :: ps => K.neg a :: uPolyNeg K ps

def uPolySub {F : Type} [DecidableEq F] (K : FinField F) (p q : UPoly F) : UPoly F :=
  uPolyAdd K p (uPolyNeg K q)

theorem evalUPoly_add {F : Type} [DecidableEq F] (K : FinField F) (p q : UPoly F) (x : F) :
    evalUPoly K (uPolyAdd K p q) x = K.add (evalUPoly K p x) (evalUPoly K q x) := by
  induction p generalizing q with
  | nil => simp [uPolyAdd, evalUPoly, K.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [uPolyAdd, evalUPoly, K.add_zero]
    | cons b qs =>
      simp only [uPolyAdd, evalUPoly, ih qs, K.mul_add]
      rw [K.add_assoc, K.add_assoc]
      congr 1
      rw [← K.add_assoc, K.add_comm b, K.add_assoc]

theorem evalUPoly_neg {F : Type} [DecidableEq F] (K : FinField F) (p : UPoly F) (x : F) :
    evalUPoly K (uPolyNeg K p) x = K.neg (evalUPoly K p x) := by
  induction p with
  | nil => simp [uPolyNeg, evalUPoly, (K.neg_eq_zero_iff K.zero).mpr rfl]
  | cons a ps ih =>
    simp only [uPolyNeg, evalUPoly, ih, K.mul_neg]
    have hneg_add : ∀ u v : F, K.add (K.neg u) (K.neg v) = K.neg (K.add u v) := by
      intro u v
      have h1 : K.add (K.add u v) (K.add (K.neg u) (K.neg v)) = K.add (K.add u v) (K.neg (K.add u v)) := by
        rw [K.add_neg]
        rw [K.add_assoc, ← K.add_assoc v, K.add_comm v (K.neg u), K.add_assoc (K.neg u),
            K.add_neg, K.add_zero, K.add_neg]
      exact K.add_left_cancel h1
    exact hneg_add a (K.mul x (evalUPoly K ps x))

theorem evalUPoly_sub {F : Type} [DecidableEq F] (K : FinField F) (p q : UPoly F) (x : F) :
    evalUPoly K (uPolySub K p q) x = K.sub (evalUPoly K p x) (evalUPoly K q x) := by
  unfold uPolySub FinField.sub
  rw [evalUPoly_add, evalUPoly_neg]

theorem uPolyAdd_length_le {F : Type} [DecidableEq F] (K : FinField F) (p q : UPoly F) (n : Nat)
    (hp : p.length ≤ n) (hq : q.length ≤ n) : (uPolyAdd K p q).length ≤ n := by
  induction p generalizing q n with
  | nil => exact hq
  | cons a ps ih =>
    cases q with
    | nil => exact hp
    | cons b qs =>
      cases n with
      | zero => simp at hp
      | succ m =>
        simp only [uPolyAdd, List.length_cons] at hp hq ⊢
        have := ih qs m (by omega) (by omega)
        omega

theorem uPolyNeg_length {F : Type} [DecidableEq F] (K : FinField F) (p : UPoly F) :
    (uPolyNeg K p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ ps ih => simp [uPolyNeg, ih]

/-- Constructive Ruffini synthetic division by `(X - r)`. -/
def ruffini {F : Type} [DecidableEq F] (K : FinField F) (r : F) : UPoly F → UPoly F × F
  | [] => ([], K.zero)
  | c :: cs =>
    let (q, rem) := ruffini K r cs
    (rem :: q, K.add c (K.mul r rem))

theorem ruffini_length {F : Type} [DecidableEq F] (K : FinField F) (r : F) (p : UPoly F) :
    (ruffini K r p).1.length = p.length := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [ruffini, ih]

theorem ruffini_spec {F : Type} [DecidableEq F] (K : FinField F) (r : F) (p : UPoly F) (x : F) :
    evalUPoly K p x = K.add (K.mul (K.sub x r) (evalUPoly K (ruffini K r p).1 x)) (ruffini K r p).2 := by
  induction p with
  | nil => simp [ruffini, evalUPoly, K.mul_zero, K.zero_add]
  | cons c cs ih =>
    simp only [ruffini, evalUPoly]
    rw [ih]
    let q := (ruffini K r cs).1
    let rem := (ruffini K r cs).2
    change K.add c (K.mul x (K.add (K.mul (K.sub x r) (evalUPoly K q x)) rem)) =
      K.add (K.mul (K.sub x r) (K.add rem (K.mul x (evalUPoly K q x)))) (K.add c (K.mul r rem))
    -- LHS: c + x * ((x - r) * q(x) + rem)
    -- RHS: (x - r) * (rem + x * q(x)) + (c + r * rem)
    rw [K.mul_add, K.mul_add]
    have hxr : K.add (K.mul (K.sub x r) rem) (K.mul r rem) = K.mul x rem := by
      unfold FinField.sub
      rw [K.add_mul, K.add_assoc, K.mul_comm (K.neg r) rem, K.mul_neg, K.mul_comm rem r,
          K.neg_add, K.add_zero]
    have hmul : K.mul x (K.mul (K.sub x r) (evalUPoly K q x)) =
        K.mul (K.sub x r) (K.mul x (evalUPoly K q x)) := by
      rw [← K.mul_assoc, K.mul_comm x (K.sub x r), K.mul_assoc]
    rw [hmul]
    have hswap4 : ∀ a b c d : F, K.add (K.add a b) (K.add c d) = K.add (K.add a d) (K.add c b) := by
      intro a b c d
      rw [K.add_assoc, K.add_assoc]
      congr 1
      rw [← K.add_assoc, K.add_comm b c, K.add_assoc, K.add_comm b d, ← K.add_assoc, K.add_comm c d, K.add_assoc]
    calc K.add c (K.add (K.mul (K.sub x r) (K.mul x (evalUPoly K q x))) (K.mul x rem))
        = K.add (K.mul x rem) (K.add c (K.mul (K.sub x r) (K.mul x (evalUPoly K q x)))) := by
            rw [K.add_comm (K.mul (K.sub x r) _), ← K.add_assoc, K.add_comm c, K.add_assoc]
      _ = K.add (K.add (K.mul (K.sub x r) rem) (K.mul r rem))
            (K.add c (K.mul (K.sub x r) (K.mul x (evalUPoly K q x)))) := by rw [← hxr]
      _ = K.add (K.add (K.mul (K.sub x r) rem) (K.mul (K.sub x r) (K.mul x (evalUPoly K q x))))
            (K.add c (K.mul r rem)) := hswap4 ..

/-- Trim trailing zero coefficients (preserving evaluation). -/
def trimZero {F : Type} [DecidableEq F] (K : FinField F) : UPoly F → UPoly F
  | [] => []
  | c :: cs =>
    match trimZero K cs with
    | [] => if c == K.zero then [] else [c]
    | cs' => c :: cs'

theorem evalUPoly_trimZero {F : Type} [DecidableEq F] (K : FinField F) (p : UPoly F) (x : F) :
    evalUPoly K (trimZero K p) x = evalUPoly K p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [trimZero, evalUPoly]
    cases h : trimZero K cs with
    | nil =>
      rw [h] at ih
      simp only [evalUPoly] at ih
      rw [← ih, K.mul_zero, K.add_zero]
      by_cases hc : c = K.zero
      · subst hc; simp [evalUPoly]
      · simp [beq_false_of_ne hc, evalUPoly, K.mul_zero, K.add_zero]
    | cons d ds =>
      rw [h] at ih
      simp only [evalUPoly] at ih ⊢
      rw [ih]

theorem trimZero_length_le {F : Type} [DecidableEq F] (K : FinField F) (p : UPoly F) :
    (trimZero K p).length ≤ p.length := by
  induction p with
  | nil => simp [trimZero]
  | cons c cs ih =>
    simp only [trimZero, List.length_cons]
    cases h : trimZero K cs with
    | nil =>
      by_cases hc : c == K.zero <;> simp [hc]
    | cons d ds =>
      rw [h] at ih; simp only [List.length_cons] at ih ⊢; omega

private def lastElem {F : Type} [DecidableEq F] (K : FinField F) : List F → F
  | [] => K.zero
  | [a] => a
  | _ :: b :: bs => lastElem K (b :: bs)

/-- A polynomial of length `≤ d + 1` that is nonzero at some point has at most `d`
    roots in any duplicate-free list `S`. -/
theorem upoly_root_bound {F : Type} [DecidableEq F] (K : FinField F) :
    ∀ (d : Nat) (p : UPoly F) (S : List F), S.Nodup →
      p.length ≤ d + 1 → (∃ x : F, evalUPoly K p x ≠ K.zero) →
      sumNat S (fun r => if evalUPoly K p r == K.zero then 1 else 0) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro p S _ hlen ⟨x, hx⟩
    cases p with
    | nil => simp [evalUPoly] at hx
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [evalUPoly, K.mul_zero, K.add_zero] at hx ⊢
        have hzero : sumNat S (fun _ => if c == K.zero then 1 else 0) = 0 := by
          have : (c == K.zero) = false := beq_false_of_ne hx
          simp only [this, Bool.false_eq_true, ↓reduceIte]
          exact sumNat_const S 0
        omega
      | cons _ _ => simp at hlen
  | succ d ih =>
    intro p S hnd hlen ⟨x0, hx0⟩
    by_cases hex : ∃ r ∈ S, evalUPoly K p r = K.zero
    · rcases hex with ⟨r, hr, hpr⟩
      have hrem : (ruffini K r p).2 = K.zero := by
        have hspec := ruffini_spec K r p r
        rw [K.sub_self, K.zero_mul, K.zero_add] at hspec
        rw [← hspec, hpr]
      have hq_last : ∀ (p' : UPoly F), lastElem K (ruffini K r p').1 = K.zero := by
        intro p'
        induction p' with
        | nil => rfl
        | cons a as ihas =>
          cases as with
          | nil => rfl
          | cons b bs =>
            simp only [ruffini]
            have h1 : lastElem K ((ruffini K r (b :: bs)).2 :: (ruffini K r (b :: bs)).1) =
                lastElem K (ruffini K r (b :: bs)).1 := by
              cases hq : (ruffini K r (b :: bs)).1 with
              | nil =>
                have := ruffini_length K r (b :: bs); rw [hq] at this; simp at this
              | cons u us => rfl
            exact h1.trans ihas
      let q := (ruffini K r p).1.dropLast
      have hq_eval : ∀ y : F, evalUPoly K q y = evalUPoly K (ruffini K r p).1 y := by
        intro y
        have hdrop : ∀ (ls : UPoly F), lastElem K ls = K.zero →
            evalUPoly K ls.dropLast y = evalUPoly K ls y := by
          intro ls
          induction ls with
          | nil => intro _; rfl
          | cons a as ihas =>
            intro hlast
            cases as with
            | nil =>
              have ha : a = K.zero := hlast
              subst ha; simp [evalUPoly, K.mul_zero, K.add_zero]
            | cons b bs =>
              simp only [List.dropLast_cons_of_ne_nil (by simp : (b :: bs) ≠ []), evalUPoly]
              have hrec := ihas hlast
              simp only [evalUPoly] at hrec ⊢
              rw [hrec]
        exact hdrop (ruffini K r p).1 (hq_last p)
      have hq_len : q.length ≤ d + 1 := by
        dsimp [q]
        rw [List.length_dropLast, ruffini_length]
        omega
      have hq_nz : evalUPoly K q x0 ≠ K.zero := by
        intro hqz
        have hspec := ruffini_spec K r p x0
        rw [← hq_eval x0, hqz, K.mul_zero, hrem, K.zero_add] at hspec
        exact hx0 hspec
      -- Split `S` into `{r}` and `S.erase r`
      have hsplit : sumNat S (fun y => if evalUPoly K p y == K.zero then 1 else 0) =
          1 + sumNat (S.erase r) (fun y => if evalUPoly K p y == K.zero then 1 else 0) := by
        have hgen : ∀ (ls : List F), ls.Nodup → r ∈ ls →
            sumNat ls (fun y => if evalUPoly K p y == K.zero then 1 else 0) =
            (if evalUPoly K p r == K.zero then 1 else 0) +
            sumNat (ls.erase r) (fun y => if evalUPoly K p y == K.zero then 1 else 0) := by
          intro ls
          induction ls with
          | nil => intro _ h; cases h
          | cons z zs ihz =>
            intro hnd' hmem
            obtain ⟨hznot, hnd''⟩ := List.nodup_cons.mp hnd'
            rw [sumNat_cons]
            by_cases hzr : z = r
            · subst hzr; simp [List.erase_cons_head]
            · have hmem' : r ∈ zs := by
                rcases List.mem_cons.mp hmem with rfl | hm
                · exact absurd rfl hzr
                · exact hm
              have hne_beq : (z == r) = false := beq_false_of_ne hzr
              rw [List.erase_cons_tail (by simp [hne_beq]), sumNat_cons, ihz hnd'' hmem']
              omega
        have := hgen S hnd hr
        simp only [hpr, beq_self_eq_true, ↓reduceIte] at this
        exact this
      -- On `S.erase r`, every root of `p` is a root of `q`
      have hle_q : sumNat (S.erase r) (fun y => if evalUPoly K p y == K.zero then 1 else 0) ≤
          sumNat (S.erase r) (fun y => if evalUPoly K q y == K.zero then 1 else 0) := by
        apply sumNat_le
        intro y hy
        have hne : y ≠ r := by
          intro heq; subst heq
          exact (List.Nodup.not_mem_erase hnd) hy
        by_cases hpy : evalUPoly K p y = K.zero
        · have hspec := ruffini_spec K r p y
          rw [hpy, ← hq_eval y, hrem, K.add_zero] at hspec
          rcases K.mul_eq_zero hspec.symm with hsub | hqy
          · exact absurd ((K.sub_eq_zero_iff y r).mp hsub) hne
          · simp [hpy, hqy]
        · simp [beq_false_of_ne hpy]
      have hih := ih q (S.erase r) (hnd.erase r) hq_len ⟨x0, hq_nz⟩
      omega
    · have hzero : sumNat S (fun y => if evalUPoly K p y == K.zero then 1 else 0) = 0 := by
        have hcongr : sumNat S (fun y => if evalUPoly K p y == K.zero then 1 else 0) =
            sumNat S (fun _ => 0) := by
          apply sumNat_congr
          intro y hy
          have hne : evalUPoly K p y ≠ K.zero := fun h => hex ⟨y, hy, h⟩
          simp [beq_false_of_ne hne]
        rw [hcongr, sumNat_const]; simp
      omega

/-! ## Section 3: Multivariate Polynomials & Hypercube Summation -/

/-- `MPoly F n`: `n`-variable polynomials over `F`, recursively as univariate
    polynomials in `x₀` whose coefficients are `(n-1)`-variable polynomials. -/
abbrev MPoly (F : Type) : Nat → Type
  | 0 => F
  | n + 1 => List (MPoly F n)

def listZipAdd {α : Type} (f : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => f a b :: listZipAdd f ps qs

def mPolyAdd {F : Type} [DecidableEq F] (K : FinField F) : {n : Nat} → MPoly F n → MPoly F n → MPoly F n
  | 0, a, b => K.add a b
  | _ + 1, p, q => listZipAdd (mPolyAdd K) p q

def mPolyScale {F : Type} [DecidableEq F] (K : FinField F) (c : F) : {n : Nat} → MPoly F n → MPoly F n
  | 0, a => K.mul c a
  | _ + 1, p => p.map (mPolyScale K c)

def mPolyZero {F : Type} [DecidableEq F] (K : FinField F) : (n : Nat) → MPoly F n
  | 0 => K.zero
  | _ + 1 => []

/-- Substitute `x₀ = r` into an `(n + 1)`-variable polynomial (Horner's rule). -/
def evalHead {F : Type} [DecidableEq F] (K : FinField F) {n : Nat} : MPoly F (n + 1) → F → MPoly F n
  | [], _ => mPolyZero K n
  | c :: cs, r => mPolyAdd K c (mPolyScale K r (evalHead K cs r))

/-- Individual degree bound: every variable has degree `≤ d` (list length `≤ d + 1`). -/
def IndDegLe {F : Type} (d : Nat) : {n : Nat} → MPoly F n → Prop
  | 0, _ => True
  | _ + 1, ps => ps.length ≤ d + 1 ∧ ∀ p ∈ ps, IndDegLe d p

/-- Sum of `P` over the Boolean hypercube `{0, 1}^n ⊆ F^n`. -/
def hypercubeSum {F : Type} [DecidableEq F] (K : FinField F) : {n : Nat} → MPoly F n → F
  | 0, a => a
  | _ + 1, ps => K.add (hypercubeSum K (evalHead K ps K.zero)) (hypercubeSum K (evalHead K ps K.one))

theorem mPolyAdd_zero_left {F : Type} [DecidableEq F] (K : FinField F) :
    ∀ {n : Nat} (p : MPoly F n), mPolyAdd K (mPolyZero K n) p = p
  | 0, a => K.zero_add a
  | _ + 1, _ => rfl

theorem hypercubeSum_zero {F : Type} [DecidableEq F] (K : FinField F) :
    ∀ (n : Nat), hypercubeSum K (mPolyZero K n) = K.zero
  | 0 => rfl
  | n + 1 => by
    change K.add (hypercubeSum K (mPolyZero K n)) (hypercubeSum K (mPolyZero K n)) = K.zero
    rw [hypercubeSum_zero K n, K.zero_add]

theorem hypercubeSum_add {F : Type} [DecidableEq F] (K : FinField F) :
    ∀ {n : Nat} (p q : MPoly F n),
      hypercubeSum K (mPolyAdd K p q) = K.add (hypercubeSum K p) (hypercubeSum K q)
  | 0, _, _ => rfl
  | n + 1, p, q => by
    have heval : ∀ (r : F) (p q : MPoly F (n + 1)),
        evalHead K (mPolyAdd K p q) r = mPolyAdd K (evalHead K p r) (evalHead K q r) := by
      intro r p
      induction p with
      | nil =>
        intro q; simp only [mPolyAdd, listZipAdd, evalHead, mPolyAdd_zero_left]
      | cons a ps ih =>
        intro q
        cases q with
        | nil =>
          simp only [mPolyAdd, listZipAdd, evalHead]
          have hzr : ∀ {m : Nat} (u : MPoly F m), mPolyAdd K u (mPolyZero K m) = u := by
            intro m
            induction m with
            | zero => intro u; exact K.add_zero u
            | succ m' _ => intro u; cases u <;> rfl
          rw [hzr]
        | cons b qs =>
          have hstep : evalHead K (mPolyAdd K (a :: ps) (b :: qs)) r =
              mPolyAdd K (mPolyAdd K a b) (mPolyScale K r (evalHead K (mPolyAdd K ps qs) r)) := rfl
          rw [hstep, ih qs]
          have hscale_add : ∀ {m : Nat} (c : F) (u v : MPoly F m),
              mPolyScale K c (mPolyAdd K u v) = mPolyAdd K (mPolyScale K c u) (mPolyScale K c v) := by
            intro m c
            induction m with
            | zero => intro u v; exact K.mul_add c u v
            | succ m' ihm =>
              intro u
              induction u with
              | nil => intro v; simp [mPolyAdd, mPolyScale, listZipAdd]
              | cons x xs ihx =>
                intro v
                cases v with
                | nil => simp [mPolyAdd, mPolyScale, listZipAdd]
                | cons y ys =>
                  simp only [mPolyAdd, mPolyScale, listZipAdd, List.map_cons, ihm]
                  congr 1; exact ihx ys
          have hadd_assoc : ∀ {m : Nat} (u v w : MPoly F m),
              mPolyAdd K (mPolyAdd K u v) w = mPolyAdd K u (mPolyAdd K v w) := by
            intro m
            induction m with
            | zero => intro u v w; exact K.add_assoc u v w
            | succ m' ihm =>
              intro u
              induction u with
              | nil => intro v w; rfl
              | cons x xs ihx =>
                intro v w
                cases v with
                | nil => rfl
                | cons y ys =>
                  cases w with
                  | nil => rfl
                  | cons z zs =>
                    simp only [mPolyAdd, listZipAdd, ihm]
                    congr 1; exact ihx ys zs
          have hadd_comm : ∀ {m : Nat} (u v : MPoly F m),
              mPolyAdd K u v = mPolyAdd K v u := by
            intro m
            induction m with
            | zero => intro u v; exact K.add_comm u v
            | succ m' ihm =>
              intro u
              induction u with
              | nil => intro v; cases v <;> rfl
              | cons x xs ihx =>
                intro v
                cases v with
                | nil => rfl
                | cons y ys =>
                  simp only [mPolyAdd, listZipAdd, ihm]
                  congr 1; exact ihx ys
          simp only [evalHead]
          rw [hscale_add, hadd_assoc, hadd_assoc]
          congr 1
          rw [← hadd_assoc, hadd_comm b, hadd_assoc]
    simp only [hypercubeSum, heval, hypercubeSum_add K]
    rw [K.add_assoc, K.add_assoc]
    congr 1
    rw [← K.add_assoc, K.add_comm (hypercubeSum K (evalHead K q K.zero)), K.add_assoc]

theorem hypercubeSum_scale {F : Type} [DecidableEq F] (K : FinField F) :
    ∀ {n : Nat} (c : F) (p : MPoly F n),
      hypercubeSum K (mPolyScale K c p) = K.mul c (hypercubeSum K p)
  | 0, _, _ => rfl
  | n + 1, c, p => by
    have heval : ∀ (r : F) (p : MPoly F (n + 1)),
        evalHead K (mPolyScale K c p) r = mPolyScale K c (evalHead K p r) := by
      intro r p
      induction p with
      | nil =>
        have hz : ∀ (m : Nat), mPolyScale K c (mPolyZero K m) = mPolyZero K m := by
          intro m; cases m with
          | zero => exact K.mul_zero c
          | succ _ => rfl
        simp [mPolyScale, evalHead, hz]
      | cons a ps ih =>
        have hstep : evalHead K (mPolyScale K c (a :: ps)) r =
            mPolyAdd K (mPolyScale K c a) (mPolyScale K r (evalHead K (mPolyScale K c ps) r)) := rfl
        rw [hstep, ih]
        have hscale_add : ∀ {m : Nat} (u v : MPoly F m),
            mPolyScale K c (mPolyAdd K u v) = mPolyAdd K (mPolyScale K c u) (mPolyScale K c v) := by
          intro m
          induction m with
          | zero => intro u v; exact K.mul_add c u v
          | succ m' ihm =>
            intro u
            induction u with
            | nil => intro v; simp [mPolyAdd, mPolyScale, listZipAdd]
            | cons x xs ihx =>
              intro v
              cases v with
              | nil => simp [mPolyAdd, mPolyScale, listZipAdd]
              | cons y ys =>
                simp only [mPolyAdd, mPolyScale, listZipAdd, List.map_cons, ihm]
                congr 1; exact ihx ys
        have hscale_comm : ∀ {m : Nat} (u : MPoly F m),
            mPolyScale K r (mPolyScale K c u) = mPolyScale K c (mPolyScale K r u) := by
          intro m
          induction m with
          | zero => intro u; simp only [mPolyScale]; rw [← K.mul_assoc, K.mul_comm r c, K.mul_assoc]
          | succ m' ihm =>
            intro u
            induction u with
            | nil => rfl
            | cons x xs _ => simp [mPolyScale, ihm]
        simp only [evalHead]
        rw [hscale_add, hscale_comm]
    simp only [hypercubeSum, heval, hypercubeSum_scale K, K.mul_add]

theorem indDegLe_add {F : Type} [DecidableEq F] (K : FinField F) (d : Nat) :
    ∀ {n : Nat} (p q : MPoly F n), IndDegLe d p → IndDegLe d q → IndDegLe d (mPolyAdd K p q)
  | 0, _, _, _, _ => trivial
  | n + 1, p, q, hp, hq => by
    induction p generalizing q with
    | nil => exact hq
    | cons a ps ih =>
      cases q with
      | nil => exact hp
      | cons b qs =>
        rcases hp with ⟨hplen, hpmem⟩
        rcases hq with ⟨hqlen, hqmem⟩
        have hrec := ih qs
          ⟨by simp at hplen; omega, fun x hx => hpmem x (List.mem_cons_of_mem _ hx)⟩
          ⟨by simp at hqlen; omega, fun x hx => hqmem x (List.mem_cons_of_mem _ hx)⟩
        refine ⟨?_, ?_⟩
        · simp only [mPolyAdd, listZipAdd, List.length_cons] at hplen hqlen ⊢
          have hlen : ∀ (u v : List (MPoly F n)), (listZipAdd (mPolyAdd K) u v).length ≤ max u.length v.length := by
            intro u
            induction u with
            | nil => intro v; simp [listZipAdd]
            | cons x xs ihx =>
              intro v; cases v with
              | nil => simp [listZipAdd]
              | cons y ys => simp only [listZipAdd, List.length_cons]; have := ihx ys; omega
          have := hlen ps qs; omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxm
          · exact indDegLe_add K d a b (hpmem a (List.mem_cons_self ..)) (hqmem b (List.mem_cons_self ..))
          · exact hrec.2 x hxm

theorem indDegLe_scale {F : Type} [DecidableEq F] (K : FinField F) (d : Nat) (c : F) :
    ∀ {n : Nat} (p : MPoly F n), IndDegLe d p → IndDegLe d (mPolyScale K c p)
  | 0, _, _ => trivial
  | _ + 1, p, ⟨hlen, hmem⟩ => by
    refine ⟨by simp [mPolyScale, hlen], ?_⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact indDegLe_scale K d c a (hmem a ha)

theorem indDegLe_zero {F : Type} [DecidableEq F] (K : FinField F) (d : Nat) :
    ∀ (n : Nat), IndDegLe d (mPolyZero K n)
  | 0 => trivial
  | _ + 1 => ⟨by simp [mPolyZero], fun _ h => by cases h⟩

theorem indDegLe_evalHead {F : Type} [DecidableEq F] (K : FinField F) (d : Nat) :
    ∀ {n : Nat} (p : MPoly F (n + 1)) (r : F), IndDegLe d p → IndDegLe d (evalHead K p r)
  | n, p, r, hp => by
    induction p with
    | nil => exact indDegLe_zero K d n
    | cons a ps ih =>
      rcases hp with ⟨hlen, hmem⟩
      exact indDegLe_add K d a _ (hmem a (List.mem_cons_self ..))
        (indDegLe_scale K d r _ (ih ⟨by simp at hlen; omega, fun x hx => hmem x (List.mem_cons_of_mem _ hx)⟩))

/-! ## Section 4: The $n$-Round Sum-Check Protocol (Completeness & Soundness) -/

/-- Honest prover's round polynomial $g(X) = \sum_{b \in \{0, 1\}^n} P(X, b)$. -/
def roundPoly {F : Type} [DecidableEq F] (K : FinField F) {n : Nat} (P : MPoly F (n + 1)) : UPoly F :=
  P.map (hypercubeSum K)

theorem roundPoly_length {F : Type} [DecidableEq F] (K : FinField F) {n : Nat} (P : MPoly F (n + 1)) :
    (roundPoly K P).length = P.length := List.length_map ..

theorem evalUPoly_roundPoly {F : Type} [DecidableEq F] (K : FinField F) {n : Nat}
    (P : MPoly F (n + 1)) (r : F) :
    evalUPoly K (roundPoly K P) r = hypercubeSum K (evalHead K P r) := by
  induction P with
  | nil => simp [roundPoly, evalUPoly, evalHead, hypercubeSum_zero]
  | cons a ps ih =>
    simp only [roundPoly, List.map_cons, evalUPoly, evalHead, hypercubeSum_add, hypercubeSum_scale]
    exact congrArg (fun z => K.add (hypercubeSum K a) (K.mul r z)) ih

theorem roundPoly_sum {F : Type} [DecidableEq F] (K : FinField F) {n : Nat} (P : MPoly F (n + 1)) :
    K.add (evalUPoly K (roundPoly K P) K.zero) (evalUPoly K (roundPoly K P) K.one) =
      hypercubeSum K P := by
  rw [evalUPoly_roundPoly, evalUPoly_roundPoly]; rfl

/-- An interactive prover strategy for the `n`-variable Sum-Check protocol. -/
def SCProver (F : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => UPoly F × (F → SCProver F n)

/-- Every univariate polynomial sent by `pr` has degree `≤ d` (length `≤ d + 1`). -/
def ProverDegLe {F : Type} (d : Nat) : {n : Nat} → SCProver F n → Prop
  | 0, _ => True
  | _ + 1, (g, next) => g.length ≤ d + 1 ∧ ∀ r : F, ProverDegLe d (next r)

/-- Number of verifier challenge vectors `r ∈ F^n` on which the Sum-Check verifier accepts. -/
def acceptCount {F : Type} [DecidableEq F] (K : FinField F) :
    {n : Nat} → MPoly F n → F → SCProver F n → Nat
  | 0, P, claim, _ => if claim == P then 1 else 0
  | _ + 1, P, claim, (g, next) =>
    if K.add (evalUPoly K g K.zero) (evalUPoly K g K.one) == claim then
      sumNat K.elems (fun r => acceptCount K (evalHead K P r) (evalUPoly K g r) (next r))
    else 0

/-- The honest prover for polynomial `P`. -/
def honestProver {F : Type} [DecidableEq F] (K : FinField F) : {n : Nat} → MPoly F n → SCProver F n
  | 0, _ => ()
  | _ + 1, P => (roundPoly K P, fun r => honestProver K (evalHead K P r))

/-- **Sum-Check Completeness**:
    When the claimed sum equals `hypercubeSum K P`, the honest prover is accepted on
    **all** `|F|^n` verifier challenge vectors. -/
theorem sumcheck_completeness {F : Type} [DecidableEq F] (K : FinField F) :
    ∀ {n : Nat} (P : MPoly F n),
      acceptCount K P (hypercubeSum K P) (honestProver K P) = K.elems.length ^ n
  | 0, P => by simp [acceptCount, hypercubeSum]
  | n + 1, P => by
    simp only [acceptCount, honestProver, roundPoly_sum K P, beq_self_eq_true, ↓reduceIte]
    have hpt : sumNat K.elems (fun r =>
        acceptCount K (evalHead K P r) (evalUPoly K (roundPoly K P) r)
          (honestProver K (evalHead K P r))) =
        sumNat K.elems (fun _ => K.elems.length ^ n) := by
      apply sumNat_congr
      intro r _
      rw [evalUPoly_roundPoly K P r]
      exact sumcheck_completeness K (evalHead K P r)
    rw [hpt, sumNat_const, Nat.pow_succ, Nat.mul_comm]

theorem acceptCount_le_pow {F : Type} [DecidableEq F] (K : FinField F) :
    ∀ {n : Nat} (P : MPoly F n) (claim : F) (pr : SCProver F n),
      acceptCount K P claim pr ≤ K.elems.length ^ n
  | 0, P, claim, _ => by
    simp only [acceptCount, Nat.pow_zero]
    split <;> omega
  | n + 1, P, claim, (g, next) => by
    simp only [acceptCount]
    split
    · calc sumNat K.elems (fun r => acceptCount K (evalHead K P r) (evalUPoly K g r) (next r))
          ≤ sumNat K.elems (fun _ => K.elems.length ^ n) :=
            sumNat_le K.elems _ _ (fun r _ => acceptCount_le_pow K ..)
        _ = K.elems.length * K.elems.length ^ n := sumNat_const ..
        _ = K.elems.length ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    · exact Nat.zero_le _

/-- **Sum-Check Soundness (Lund–Fortnow–Karloff–Nisan 1990 / Shamir 1992)**:
    If `claim ≠ hypercubeSum K P`, then for **every** prover `pr` sending polynomials
    of degree `≤ d`,
    `|F| · acceptCount K P claim pr ≤ n · d · |F|^n`
    (i.e. acceptance probability is at most `n · d / |F|`). -/
theorem sumcheck_soundness {F : Type} [DecidableEq F] (K : FinField F) (d : Nat) :
    ∀ {n : Nat} (P : MPoly F n) (claim : F) (pr : SCProver F n),
      IndDegLe d P → ProverDegLe d pr → claim ≠ hypercubeSum K P →
      K.elems.length * acceptCount K P claim pr ≤ n * d * K.elems.length ^ n
  | 0, P, claim, _, _, _, hne => by
    simp only [acceptCount, hypercubeSum] at hne ⊢
    simp [beq_false_of_ne hne]
  | n + 1, P, claim, (g, next), hPdeg, ⟨hgdeg, hnextdeg⟩, hne => by
    simp only [acceptCount]
    by_cases hsum : (K.add (evalUPoly K g K.zero) (evalUPoly K g K.one) == claim) = true
    · simp only [hsum, ↓reduceIte]
      have hsum_eq : K.add (evalUPoly K g K.zero) (evalUPoly K g K.one) = claim := eq_of_beq hsum
      -- The difference polynomial `diff = g - roundPoly K P` has length ≤ d + 1 and is nonzero!
      let h := roundPoly K P
      let diff := uPolySub K g h
      have hdiff_len : diff.length ≤ d + 1 := by
        dsimp [diff, uPolySub]
        apply uPolyAdd_length_le K g (uPolyNeg K h) (d + 1) hgdeg
        rw [uPolyNeg_length, roundPoly_length]
        exact hPdeg.1
      have hdiff_nz : ∃ x : F, evalUPoly K diff x ≠ K.zero := by
        apply Classical.byContradiction
        intro hall
        have h0 : evalUPoly K diff K.zero = K.zero :=
          Classical.byContradiction (fun hnz => hall ⟨K.zero, hnz⟩)
        have h1 : evalUPoly K diff K.one = K.zero :=
          Classical.byContradiction (fun hnz => hall ⟨K.one, hnz⟩)
        rw [evalUPoly_sub] at h0 h1
        have heq0 : evalUPoly K g K.zero = evalUPoly K h K.zero := (K.sub_eq_zero_iff ..).mp h0
        have heq1 : evalUPoly K g K.one = evalUPoly K h K.one := (K.sub_eq_zero_iff ..).mp h1
        have hclaim : claim = hypercubeSum K P := by
          rw [← hsum_eq, heq0, heq1]; exact roundPoly_sum K P
        exact hne hclaim
      have hroots : sumNat K.elems (fun r => if evalUPoly K diff r == K.zero then 1 else 0) ≤ d :=
        upoly_root_bound K d diff K.elems K.elems_nodup hdiff_len hdiff_nz
      -- Bound `|F| * acceptCount(P_r, g(r), next r)` pointwise for each `r ∈ K.elems`:
      --   - if `diff(r) = 0` (at most `d` roots): `|F| * acceptCount ≤ |F| * |F|^n = |F|^(n+1)`
      --   - if `diff(r) ≠ 0`: `g(r) ≠ hypercubeSum(P_r)`, so by IH `|F| * acceptCount ≤ n * d * |F|^n`
      have hpt : ∀ r ∈ K.elems,
          K.elems.length * acceptCount K (evalHead K P r) (evalUPoly K g r) (next r) ≤
          (if evalUPoly K diff r == K.zero then K.elems.length ^ (n + 1) else 0) +
          n * d * K.elems.length ^ n := by
        intro r _
        by_cases hr : evalUPoly K diff r = K.zero
        · simp only [hr, beq_self_eq_true, ↓reduceIte]
          have hpow := acceptCount_le_pow K (evalHead K P r) (evalUPoly K g r) (next r)
          have h1 : K.elems.length * acceptCount K (evalHead K P r) (evalUPoly K g r) (next r) ≤
              K.elems.length ^ (n + 1) := by
            calc K.elems.length * acceptCount K (evalHead K P r) (evalUPoly K g r) (next r)
                ≤ K.elems.length * K.elems.length ^ n := Nat.mul_le_mul_left _ hpow
              _ = K.elems.length ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.le_add_right_of_le h1
        · have hneq : evalUPoly K g r ≠ hypercubeSum K (evalHead K P r) := by
            intro heq
            apply hr
            dsimp [diff]
            rw [evalUPoly_sub, evalUPoly_roundPoly K P r, heq, K.sub_self]
          have hih := sumcheck_soundness K d (evalHead K P r) (evalUPoly K g r) (next r)
            (indDegLe_evalHead K d P r hPdeg) (hnextdeg r) hneq
          simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact hih
      rw [← sumNat_mul_left]
      calc sumNat K.elems (fun r => K.elems.length * acceptCount K (evalHead K P r) (evalUPoly K g r) (next r))
          ≤ sumNat K.elems (fun r =>
              (if evalUPoly K diff r == K.zero then K.elems.length ^ (n + 1) else 0) +
              n * d * K.elems.length ^ n) := sumNat_le K.elems _ _ hpt
        _ = sumNat K.elems (fun r => if evalUPoly K diff r == K.zero then K.elems.length ^ (n + 1) else 0) +
            sumNat K.elems (fun _ => n * d * K.elems.length ^ n) := sumNat_add ..
        _ = sumNat K.elems (fun r => if evalUPoly K diff r == K.zero then 1 else 0) * K.elems.length ^ (n + 1) +
            K.elems.length * (n * d * K.elems.length ^ n) := by
            rw [sumNat_const]
            congr 1
            have hsc : ∀ (ls : List F),
                sumNat ls (fun r => if evalUPoly K diff r == K.zero then K.elems.length ^ (n + 1) else 0) =
                sumNat ls (fun r => if evalUPoly K diff r == K.zero then 1 else 0) * K.elems.length ^ (n + 1) := by
              intro ls
              induction ls with
              | nil => simp [sumNat_nil]
              | cons y ys ihy =>
                rw [sumNat_cons, sumNat_cons, ihy]
                cases (evalUPoly K diff y == K.zero) <;> simp [Nat.add_mul]
            exact hsc K.elems
        _ ≤ d * K.elems.length ^ (n + 1) + K.elems.length * (n * d * K.elems.length ^ n) := by
            have := Nat.mul_le_mul_right (K.elems.length ^ (n + 1)) hroots; omega
        _ = (n + 1) * d * K.elems.length ^ (n + 1) := by
            have hpow : K.elems.length * (n * d * K.elems.length ^ n) =
                n * d * K.elems.length ^ (n + 1) := by
              rw [Nat.pow_succ]; ac_rfl
            rw [hpow, Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
    · simp only [hsum, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _

/-! ## Section 5: Shamir's Linearization Operator for TQBF ∈ IP -/

/-- Shamir's degree-1 linearization operator $L(f)(x) = (1 - x) \cdot f(0) + x \cdot f(1)$,
    represented as the degree-$\le 1$ polynomial `[f 0, f 1 - f 0]`. -/
def shamirLinPoly {F : Type} [DecidableEq F] (K : FinField F) (f0 f1 : F) : UPoly F :=
  [f0, K.sub f1 f0]

theorem shamir_linearization {F : Type} [DecidableEq F] (K : FinField F) (f0 f1 : F) :
    (shamirLinPoly K f0 f1).length = 2 ∧
    evalUPoly K (shamirLinPoly K f0 f1) K.zero = f0 ∧
    evalUPoly K (shamirLinPoly K f0 f1) K.one = f1 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [shamirLinPoly, evalUPoly, K.zero_mul, K.add_zero]
  · simp only [shamirLinPoly, evalUPoly, K.mul_zero, K.add_zero, K.one_mul]
    unfold FinField.sub
    rw [K.add_comm f0, K.add_assoc, K.neg_add, K.add_zero]

end ComplexityTheory.SumCheckIPPSPACE

#print axioms ComplexityTheory.SumCheckIPPSPACE.upoly_root_bound
#print axioms ComplexityTheory.SumCheckIPPSPACE.sumcheck_completeness
#print axioms ComplexityTheory.SumCheckIPPSPACE.sumcheck_soundness
#print axioms ComplexityTheory.SumCheckIPPSPACE.shamir_linearization
