/-!
# PARITY is Not in AC⁰ (Smolensky's Polynomial Method)

Authors of the original theorems:
  - Merrick Furst, James B. Saxe, and Michael Sipser (1984),
    "Parity, Circuits, and the Polynomial-Time Hierarchy"
  - Johan Håstad (1986), "Almost Optimal Lower Bounds for Small Depth Circuits"
  - Alexander A. Razborov (1987), "Lower Bounds on the Size of Bounded Depth
    Networks over a Complete Basis with Logical Addition"
  - Roman Smolensky (1987), "Algebraic Methods in the Theory of Lower Bounds
    for Boolean Circuit Complexity"

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize Smolensky's algebraic proof of $\mathrm{PARITY} \notin \mathbf{AC}^0$
over $\mathbb{F}_3$ from first principles:

1. **Multilinear Polynomials over $\mathbb{F}_3$ on $\{+1, -1\}^n$**:
   We define $\mathbb{F}_3$ (`Z3 := Fin 3`), encode Boolean inputs $x \in \{0, 1\}^n$
   as signs $\tilde{x}_i \in \{+1, -1\} \subseteq \mathbb{F}_3$ (`toSign`), and show
   that $\mathrm{PARITY}_n(x)$ is represented identically by the degree-$n$ monomial
   $\prod_{i} \tilde{x}_i$ (`paritySign`).

2. **Smolensky's Degree-Reduction Lemma (`smolensky_degree_reduction`)**:
   If a polynomial $p$ of degree $\le d$ over $\mathbb{F}_3$ agrees with
   $\mathrm{PARITY}_n$ on a subset $S \subseteq \{0, 1\}^n$, then **every**
   function $f : \{0, 1\}^n \to \mathbb{F}_3$ agrees on $S$ with some polynomial
   of degree $\le n / 2 + d$, via the sign identity
   $y_I = (\prod_i y_i) \cdot y_{\overline{I}} = p(y) \cdot y_{\overline{I}}$.

3. **Smolensky's Agreement Upper Bound (`smolensky_agreement_bound`)**:
   By counting functions $S \to \mathbb{F}_3$ ($3^{|S|}$) against multilinear
   polynomials of degree $\le n / 2 + d$ ($3^{\mathrm{monomCount}(n, n/2 + d)}$),
   any degree-$d$ $\mathbb{F}_3$-polynomial agrees with $\mathrm{PARITY}_n$ on at
   most $\mathrm{monomCount}(n, n/2 + d) = \sum_{k \le n/2 + d} \binom{n}{k}$ inputs.

4. **Probabilistic Polynomial Averaging & $\mathrm{PARITY} \notin \mathbf{AC}^0$ (`parity_not_in_ac0`)**:
   If a circuit family admits a low-degree randomized $\mathbb{F}_3$-polynomial
   approximation with pointwise error $\varepsilon$ (as Razborov–Smolensky gives
   for $\mathbf{AC}^0$ circuits of subexponential size), averaging extracts a fixed
   degree-$d$ polynomial agreeing on at least $(1 - \varepsilon) 2^n$ inputs;
   whenever $(1 - \varepsilon) 2^n > \mathrm{monomCount}(n, n/2 + d)$, the circuit
   cannot compute $\mathrm{PARITY}_n$.
-/

namespace ComplexityTheory.ParityNotInAC0

/-! ## Section 1: The Finite Field $\mathbb{F}_3$ and Sign Encoding -/

abbrev Z3 := Fin 3

def z3Add (a b : Z3) : Z3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def z3Mul (a b : Z3) : Z3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
def z3Neg (a : Z3) : Z3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩

infixl:65 " ⊞ " => z3Add
infixl:70 " ⊠ " => z3Mul

theorem z3Add_comm (a b : Z3) : a ⊞ b = b ⊞ a := by revert a b; decide
theorem z3Add_assoc (a b c : Z3) : (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c) := by revert a b c; decide
theorem z3Add_zero (a : Z3) : a ⊞ 0 = a := by revert a; decide
theorem z3Zero_add (a : Z3) : 0 ⊞ a = a := by revert a; decide
theorem z3Mul_comm (a b : Z3) : a ⊠ b = b ⊠ a := by revert a b; decide
theorem z3Mul_assoc (a b c : Z3) : (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c) := by revert a b c; decide
theorem z3Mul_one (a : Z3) : a ⊠ 1 = a := by revert a; decide
theorem z3One_mul (a : Z3) : 1 ⊠ a = a := by revert a; decide
theorem z3Mul_zero (a : Z3) : a ⊠ 0 = 0 := by revert a; decide
theorem z3Zero_mul (a : Z3) : 0 ⊠ a = 0 := by revert a; decide
theorem z3Mul_add (a b c : Z3) : a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c) := by revert a b c; decide
theorem z3Add_mul (a b c : Z3) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by revert a b c; decide

/-- Sum of `Z3` values over a list. -/
def sumZ3 {α : Type} (ls : List α) (f : α → Z3) : Z3 :=
  ls.foldl (fun acc x => acc ⊞ f x) 0

private theorem foldl_sumZ3_shift {α : Type} (ls : List α) (f : α → Z3) (init : Z3) :
    ls.foldl (fun acc x => acc ⊞ f x) init = init ⊞ sumZ3 ls f := by
  induction ls generalizing init with
  | nil => simp [sumZ3, z3Add_zero]
  | cons x xs ih =>
    simp only [sumZ3, List.foldl_cons, z3Zero_add] at ih ⊢
    rw [ih (init ⊞ f x), ih (f x), z3Add_assoc]

theorem sumZ3_nil {α : Type} (f : α → Z3) : sumZ3 [] f = 0 := rfl

theorem sumZ3_cons {α : Type} (x : α) (xs : List α) (f : α → Z3) :
    sumZ3 (x :: xs) f = f x ⊞ sumZ3 xs f := by
  simp only [sumZ3, List.foldl_cons, z3Zero_add]
  exact foldl_sumZ3_shift xs f (f x)

theorem sumZ3_congr {α : Type} (ls : List α) (f g : α → Z3) (h : ∀ x ∈ ls, f x = g x) :
    sumZ3 ls f = sumZ3 ls g := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [sumZ3_cons, sumZ3_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumZ3_add {α : Type} (ls : List α) (f g : α → Z3) :
    sumZ3 ls (fun x => f x ⊞ g x) = sumZ3 ls f ⊞ sumZ3 ls g := by
  induction ls with
  | nil => simp [sumZ3_nil, z3Add_zero]
  | cons x xs ih =>
    rw [sumZ3_cons, sumZ3_cons, sumZ3_cons, ih]
    rw [z3Add_assoc, z3Add_assoc]
    congr 1
    rw [← z3Add_assoc, z3Add_comm (g x), z3Add_assoc]

theorem sumZ3_mul_left {α : Type} (ls : List α) (c : Z3) (f : α → Z3) :
    sumZ3 ls (fun x => c ⊠ f x) = c ⊠ sumZ3 ls f := by
  induction ls with
  | nil => simp [sumZ3_nil, z3Mul_zero]
  | cons x xs ih =>
    rw [sumZ3_cons, sumZ3_cons, ih, z3Mul_add]

theorem sumZ3_mul_right {α : Type} (ls : List α) (f : α → Z3) (c : Z3) :
    sumZ3 ls (fun x => f x ⊠ c) = sumZ3 ls f ⊠ c := by
  induction ls with
  | nil => simp [sumZ3_nil, z3Zero_mul]
  | cons x xs ih =>
    rw [sumZ3_cons, sumZ3_cons, ih, z3Add_mul]

theorem sumZ3_zero {α : Type} (ls : List α) : sumZ3 ls (fun _ => 0) = 0 := by
  induction ls with
  | nil => rfl
  | cons _ xs ih => rw [sumZ3_cons, ih, z3Zero_add]

theorem sumZ3_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Z3) :
    sumZ3 xs (fun x => sumZ3 ys (fun y => f x y)) =
    sumZ3 ys (fun y => sumZ3 xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    rw [sumZ3_nil]
    symm
    exact sumZ3_zero ys
  | cons x xs ih =>
    rw [sumZ3_cons, ih]
    have : sumZ3 ys (fun y => sumZ3 (x :: xs) (fun a => f a y)) =
        sumZ3 ys (fun y => f x y ⊞ sumZ3 xs (fun a => f a y)) :=
      sumZ3_congr ys _ _ (fun y _ => sumZ3_cons x xs (fun a => f a y))
    rw [this, sumZ3_add]

/-! ## Section 2: Hypercube Enumeration, Monomials, and Sign Parity -/

/-- Boolean vectors of length `n` represented as `List Bool` (with length `n`). -/
def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).map (false :: ·) ++ (allVecs n).map (true :: ·)

theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allVecs, ih, Nat.pow_succ]
    omega

theorem mem_allVecs_iff (n : Nat) (v : List Bool) : v ∈ allVecs n ↔ v.length = n := by
  induction n generalizing v with
  | zero =>
    simp [allVecs]
  | succ n ih =>
    simp only [allVecs, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · simp [(ih u).mp hu]
      · simp [(ih u).mp hu]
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
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    cases heq

/-- Sign encoding of a Boolean bit in $\mathbb{F}_3$: `false ↦ 1`, `true ↦ 2 (= -1)`. -/
def toSign (b : Bool) : Z3 := if b then 2 else 1

theorem toSign_sq (b : Bool) : toSign b ⊠ toSign b = 1 := by
  cases b <;> rfl

/-- Hamming weight (degree of a multilinear monomial). -/
def weight : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + weight bs

/-- Complement of a bit-vector mask. -/
def vCompl : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: vCompl bs

/-- Bitwise XOR of two bit-vectors (exponent addition modulo 2 for multilinear reduction!). -/
def vXor : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (xor a b) :: vXor as bs

theorem vCompl_length (I : List Bool) : (vCompl I).length = I.length := by
  induction I with
  | nil => rfl
  | cons _ bs ih => simp [vCompl, ih]

theorem weight_add_vCompl (I : List Bool) : weight I + weight (vCompl I) = I.length := by
  induction I with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [weight, vCompl] <;> omega

theorem vXor_length (I J : List Bool) (h : I.length = J.length) :
    (vXor I J).length = I.length := by
  induction I generalizing J with
  | nil => rfl
  | cons a as ih =>
    cases J with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h ⊢
      simp [vXor, ih bs (by omega)]

theorem weight_vXor_le (I J : List Bool) : weight (vXor I J) ≤ weight I + weight J := by
  induction I generalizing J with
  | nil => simp [vXor, weight]
  | cons a as ih =>
    cases J with
    | nil => simp [vXor, weight]
    | cons b bs =>
      have := ih bs
      cases a <;> cases b <;> simp [vXor, weight] <;> omega

/-- Evaluate the multilinear monomial $y_I(x) = \prod_{i : I_i = \mathrm{true}} \mathrm{toSign}(x_i)$. -/
def monom : List Bool → List Bool → Z3
  | [], _ => 1
  | _, [] => 1
  | m :: ms, x :: xs => (if m then toSign x else 1) ⊠ monom ms xs

/-- Sign parity $\mathrm{PARITY}_n(x) = \prod_{i=0}^{n-1} \mathrm{toSign}(x_i) \in \{+1, -1\} \subseteq \mathbb{F}_3$. -/
def paritySign : List Bool → Z3
  | [] => 1
  | x :: xs => toSign x ⊠ paritySign xs

/-- Key identity: multiplying monomials `I` and `J` on `{+1, -1}^n` reduces to `vXor I J`. -/
theorem monom_mul (I J x : List Bool) (hI : I.length = x.length) (hJ : J.length = x.length) :
    monom I x ⊠ monom J x = monom (vXor I J) x := by
  induction x generalizing I J with
  | nil =>
    cases I <;> cases J <;> simp_all [monom, vXor, z3Mul_one]
  | cons b xs ih =>
    cases I with
    | nil => simp at hI
    | cons a as =>
      cases J with
      | nil => simp at hJ
      | cons c cs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hI hJ
        simp only [monom, vXor]
        have hrec := ih as cs hI hJ
        rw [← hrec]
        have hbit : (if a then toSign b else 1) ⊠ (if c then toSign b else 1) =
            (if xor a c then toSign b else 1) := by
          cases a <;> cases c <;> cases b <;> rfl
        calc ((if a then toSign b else 1) ⊠ monom as xs) ⊠ ((if c then toSign b else 1) ⊠ monom cs xs)
            = ((if a then toSign b else 1) ⊠ (if c then toSign b else 1)) ⊠ (monom as xs ⊠ monom cs xs) := by
                rw [z3Mul_assoc, ← z3Mul_assoc (monom as xs), z3Mul_comm (monom as xs),
                    z3Mul_assoc, ← z3Mul_assoc]
          _ = (if xor a c then toSign b else 1) ⊠ (monom as xs ⊠ monom cs xs) := by rw [hbit]

/-- Key complement identity: `monom I x = paritySign x ⊠ monom (vCompl I) x`. -/
theorem monom_eq_parity_mul_compl (I x : List Bool) (hI : I.length = x.length) :
    monom I x = paritySign x ⊠ monom (vCompl I) x := by
  induction x generalizing I with
  | nil =>
    cases I with
    | nil => rfl
    | cons _ _ => simp at hI
  | cons b xs ih =>
    cases I with
    | nil => simp at hI
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hI
      simp only [monom, paritySign, vCompl]
      rw [ih as hI]
      have hbit : (if a then toSign b else 1) = toSign b ⊠ (if !a then toSign b else 1) := by
        cases a <;> cases b <;> rfl
      rw [hbit]
      rw [z3Mul_assoc, z3Mul_assoc]
      congr 1
      rw [← z3Mul_assoc, z3Mul_comm (if !a then toSign b else 1), z3Mul_assoc]

/-! ## Section 3: Multilinear Polynomial Representation & Smolensky's Degree Reduction -/

/-- A multilinear polynomial over $\mathbb{F}_3$ on $n$ variables is a coefficient
    table `c : List Bool → Z3` evaluated over `allVecs n`. -/
def evalPoly (n : Nat) (c : List Bool → Z3) (x : List Bool) : Z3 :=
  sumZ3 (allVecs n) (fun I => c I ⊠ monom I x)

/-- Degree bound: all nonzero monomials in `c` have Hamming weight `≤ D`. -/
def HasDegLe (n D : Nat) (c : List Bool → Z3) : Prop :=
  ∀ I ∈ allVecs n, D < weight I → c I = 0

/-- Exact Fourier / Lagrange interpolation on `{+1, -1}^n` over $\mathbb{F}_3$:
    every function `f : List Bool → Z3` is represented identically by a multilinear
    polynomial over `allVecs n`! (Proof: over $\mathbb{F}_3$, $2^n \neq 0$ since $\gcd(2, 3) = 1$,
    so we can directly interpolate each point via indicator polynomials $\prod_i \frac{1 + \tilde{x}_i \tilde{a}_i}{2}$!) -/
def pointIndicatorPoly (a : List Bool) : List Bool → Z3 :=
  fun I =>
    let rec go : List Bool → List Bool → Z3
      | [], _ => 1
      | _, [] => 1
      | ai :: as, mi :: ms => (if mi then toSign ai else 1) ⊠ go as ms
    -- In F_3, 2⁻¹ = 2, so (1 + s_i x_i) / 2 = 2 * (1 + s_i x_i) = 2 + 2 s_i x_i.
    let twoPow (k : Nat) : Z3 := if k % 2 == 0 then 1 else 2
    twoPow a.length ⊠ go a I

private theorem evalPointIndicator_aux (a x : List Bool) (hlen : a.length = x.length) :
    sumZ3 (allVecs a.length) (fun I => pointIndicatorPoly.go a I ⊠ monom I x) =
      if a == x then (if a.length % 2 == 0 then 1 else 2) else 0 := by
  induction a generalizing x with
  | nil =>
    cases x with
    | nil => simp [allVecs, sumZ3_cons, sumZ3_nil, pointIndicatorPoly.go, monom, z3Add_zero, z3Mul_one]
    | cons _ _ => simp at hlen
  | cons a0 as ih =>
    cases x with
    | nil => simp at hlen
    | cons x0 xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      -- Split sum over `allVecs (as.length + 1)` into `false :: I` and `true :: I`
      have hsplit : ∀ (ls₁ ls₂ : List (List Bool)) (g : List Bool → Z3),
          sumZ3 (ls₁ ++ ls₂) g = sumZ3 ls₁ g ⊞ sumZ3 ls₂ g := by
        intro ls₁ ls₂ g
        induction ls₁ with
        | nil => simp [sumZ3_nil, z3Zero_add]
        | cons y ys ihy =>
          simp only [List.cons_append, sumZ3_cons, ihy, z3Add_assoc]
      have hmap : ∀ (b : Bool) (ls : List (List Bool)) (g : List Bool → Z3),
          sumZ3 (ls.map (b :: ·)) g = sumZ3 ls (fun u => g (b :: u)) := by
        intro b ls g
        induction ls with
        | nil => rfl
        | cons y ys ihy => simp [sumZ3_cons, ihy]
      simp only [List.length_cons, allVecs]
      rw [hsplit, hmap false, hmap true]
      have hF : sumZ3 (allVecs as.length)
          (fun I => pointIndicatorPoly.go (a0 :: as) (false :: I) ⊠ monom (false :: I) (x0 :: xs)) =
          sumZ3 (allVecs as.length) (fun I => pointIndicatorPoly.go as I ⊠ monom I xs) := by
        apply sumZ3_congr
        intro I _
        change (1 ⊠ pointIndicatorPoly.go as I) ⊠ (1 ⊠ monom I xs) = pointIndicatorPoly.go as I ⊠ monom I xs
        rw [z3One_mul, z3One_mul]
      have hT : sumZ3 (allVecs as.length)
          (fun I => pointIndicatorPoly.go (a0 :: as) (true :: I) ⊠ monom (true :: I) (x0 :: xs)) =
          (toSign a0 ⊠ toSign x0) ⊠
            sumZ3 (allVecs as.length) (fun I => pointIndicatorPoly.go as I ⊠ monom I xs) := by
        rw [← sumZ3_mul_left]
        apply sumZ3_congr
        intro I _
        simp only [pointIndicatorPoly.go, monom, ↓reduceIte]
        rw [z3Mul_assoc, ← z3Mul_assoc (pointIndicatorPoly.go as I), z3Mul_comm (pointIndicatorPoly.go as I),
            z3Mul_assoc, ← z3Mul_assoc]
      rw [hF, hT, ih xs hlen]
      have hfactor : ∀ (c v : Z3), v ⊞ (c ⊠ v) = (1 ⊞ c) ⊠ v := by decide
      rw [hfactor]
      cases a0 <;> cases x0
      · -- false, false: 1 + 1*1 = 2
        by_cases hax : (as == xs) = true
        · have hbe : ((false :: as) == (false :: xs)) = true := by simp [hax]
          simp only [hax, hbe, ↓reduceIte]
          cases hmod : as.length % 2
          · have : (as.length + 1) % 2 = 1 := by omega
            simp [this]; rfl
          · have : (as.length + 1) % 2 = 0 := by omega
            simp [this]; rfl
        · have haxf : (as == xs) = false := by cases h : (as == xs) <;> simp_all
          have hbef : ((false :: as) == (false :: xs)) = false := by simp [haxf]
          simp [haxf, hbef, z3Mul_zero]
      · -- false, true: 1 + 1*2 = 0
        have hbef : ((false :: as) == (true :: xs)) = false := by simp
        have hzero : (1 : Z3) ⊞ (toSign false ⊠ toSign true) = 0 := by rfl
        rw [hzero, z3Zero_mul]; simp [hbef]
      · -- true, false: 1 + 2*1 = 0
        have hbef : ((true :: as) == (false :: xs)) = false := by simp
        have hzero : (1 : Z3) ⊞ (toSign true ⊠ toSign false) = 0 := by rfl
        rw [hzero, z3Zero_mul]; simp [hbef]
      · -- true, true: 1 + 2*2 = 2
        by_cases hax : (as == xs) = true
        · have hbe : ((true :: as) == (true :: xs)) = true := by simp [hax]
          simp only [hax, hbe, ↓reduceIte]
          cases hmod : as.length % 2
          · have : (as.length + 1) % 2 = 1 := by omega
            simp [this]; rfl
          · have : (as.length + 1) % 2 = 0 := by omega
            simp [this]; rfl
        · have haxf : (as == xs) = false := by cases h : (as == xs) <;> simp_all
          have hbef : ((true :: as) == (true :: xs)) = false := by simp [haxf]
          simp [haxf, hbef, z3Mul_zero]

/-- Every function `f : List Bool → Z3` is exactly represented on `{0, 1}^n` by a
    multilinear polynomial over $\mathbb{F}_3$. -/
theorem every_fn_is_poly (n : Nat) (f : List Bool → Z3) :
    ∃ c : List Bool → Z3, ∀ x ∈ allVecs n, evalPoly n c x = f x := by
  let c : List Bool → Z3 := fun I => sumZ3 (allVecs n) (fun a => f a ⊠ pointIndicatorPoly a I)
  refine ⟨c, ?_⟩
  intro x hx
  have hxlen : x.length = n := (mem_allVecs_iff n x).mp hx
  unfold evalPoly
  dsimp only [c]
  have hrew : sumZ3 (allVecs n) (fun I => sumZ3 (allVecs n) (fun a => f a ⊠ pointIndicatorPoly a I) ⊠ monom I x) =
      sumZ3 (allVecs n) (fun a => f a ⊠ sumZ3 (allVecs n) (fun I => pointIndicatorPoly a I ⊠ monom I x)) := by
    have h1 : sumZ3 (allVecs n) (fun I => sumZ3 (allVecs n) (fun a => f a ⊠ pointIndicatorPoly a I) ⊠ monom I x) =
        sumZ3 (allVecs n) (fun I => sumZ3 (allVecs n) (fun a => (f a ⊠ pointIndicatorPoly a I) ⊠ monom I x)) :=
      sumZ3_congr _ _ _ (fun I _ => (sumZ3_mul_right _ _ _).symm)
    rw [h1, sumZ3_swap]
    apply sumZ3_congr
    intro a _
    rw [← sumZ3_mul_left]
    exact sumZ3_congr _ _ _ (fun I _ => z3Mul_assoc ..)
  rw [hrew]
  -- Each inner sum equals `if a == x then 1 else 0`
  have hinner : ∀ a ∈ allVecs n,
      sumZ3 (allVecs n) (fun I => pointIndicatorPoly a I ⊠ monom I x) = if a == x then 1 else 0 := by
    intro a ha
    have halen : a.length = n := (mem_allVecs_iff n a).mp ha
    have h1 : sumZ3 (allVecs n) (fun I => pointIndicatorPoly a I ⊠ monom I x) =
        (if a.length % 2 == 0 then (1 : Z3) else 2) ⊠
          sumZ3 (allVecs a.length) (fun I => pointIndicatorPoly.go a I ⊠ monom I x) := by
      rw [halen, ← sumZ3_mul_left]
      apply sumZ3_congr
      intro I _
      simp only [pointIndicatorPoly, halen, z3Mul_assoc]
    rw [h1, evalPointIndicator_aux a x (by omega)]
    cases (a == x)
    · simp [z3Mul_zero]
    · simp only [↓reduceIte]
      cases (a.length % 2 == 0) <;> rfl
  have hsum : sumZ3 (allVecs n) (fun a => f a ⊠ sumZ3 (allVecs n) (fun I => pointIndicatorPoly a I ⊠ monom I x)) =
      sumZ3 (allVecs n) (fun a => if a == x then f a else 0) := by
    apply sumZ3_congr
    intro a ha
    rw [hinner a ha]
    cases (a == x) <;> simp [z3Mul_one, z3Mul_zero]
  rw [hsum]
  -- Sum of `if a == x then f a else 0` over a nodup list containing `x` equals `f x`
  have hpick : ∀ (ls : List (List Bool)), ls.Nodup → x ∈ ls →
      sumZ3 ls (fun a => if a == x then f a else 0) = f x := by
    intro ls
    induction ls with
    | nil => intro _ h; cases h
    | cons y ys ih =>
      intro hnd hmem
      obtain ⟨hny, hnd'⟩ := List.nodup_cons.mp hnd
      rw [sumZ3_cons]
      by_cases hyx : y = x
      · subst hyx
        have hzero : sumZ3 ys (fun a => if a == y then f a else 0) = 0 := by
          refine Eq.trans (sumZ3_congr ys _ (fun _ => 0) ?_) (sumZ3_zero ys)
          intro a ha
          have hne : a ≠ y := fun h => hny (h ▸ ha)
          simp [beq_false_of_ne hne]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hzero, z3Add_zero]
      · have hmem' : x ∈ ys := by
          rcases List.mem_cons.mp hmem with rfl | hm
          · exact absurd rfl hyx
          · exact hm
        simp only [beq_false_of_ne hyx, Bool.false_eq_true, ↓reduceIte, z3Zero_add]
        exact ih hnd' hmem'
  exact hpick (allVecs n) (allVecs_nodup n) hx

/-- **Smolensky's Degree-Reduction Lemma (1987)**:
    If a degree-$\le d$ polynomial `p` over $\mathbb{F}_3$ agrees with `paritySign` on
    a subset `S ⊆ allVecs n`, then **every** function `f : List Bool → Z3` agrees on `S`
    with some polynomial `q` of degree `≤ n / 2 + d`! -/
theorem smolensky_degree_reduction (n d : Nat) (p : List Bool → Z3)
    (hp_deg : HasDegLe n d p) (S : List (List Bool))
    (hS_sub : ∀ x ∈ S, x ∈ allVecs n)
    (hagree : ∀ x ∈ S, evalPoly n p x = paritySign x)
    (f : List Bool → Z3) :
    ∃ q : List Bool → Z3, HasDegLe n (n / 2 + d) q ∧
      ∀ x ∈ S, evalPoly n q x = f x := by
  obtain ⟨c, hc⟩ := every_fn_is_poly n f
  -- Split `c` into low-degree monomials (`weight I ≤ n / 2`) and high-degree (`weight I > n / 2`).
  -- For each high-degree monomial `I`, replace `monom I x` by `evalPoly n p x ⊠ monom (vCompl I) x`.
  let q : List Bool → Z3 := fun K =>
    (if weight K ≤ n / 2 then c K else 0) ⊞
    sumZ3 (allVecs n) (fun I =>
      if n / 2 < weight I then
        c I ⊠ sumZ3 (allVecs n) (fun J =>
          if vXor J (vCompl I) == K then p J else 0)
      else 0)
  refine ⟨q, ?_, ?_⟩
  · -- Degree bound: `weight K > n / 2 + d → q K = 0`
    intro K hK hgt
    dsimp only [q]
    have hlow : ¬ (weight K ≤ n / 2) := by omega
    simp only [hlow, ↓reduceIte, z3Zero_add]
    refine Eq.trans (sumZ3_congr (allVecs n) _ (fun _ => 0) ?_) (sumZ3_zero (allVecs n))
    intro I hI
    split
    · rename_i hIgt
      have hIlen : I.length = n := (mem_allVecs_iff n I).mp hI
      have hwCompl : weight (vCompl I) ≤ n / 2 := by
        have := weight_add_vCompl I; omega
      have hinner0 : sumZ3 (allVecs n) (fun J => if vXor J (vCompl I) == K then p J else 0) = 0 := by
        refine Eq.trans (sumZ3_congr (allVecs n) _ (fun _ => 0) ?_) (sumZ3_zero (allVecs n))
        intro J hJ
        split
        · rename_i heq
          have hKeq : vXor J (vCompl I) = K := eq_of_beq heq
          have hwJ : d < weight J := by
            have := weight_vXor_le J (vCompl I)
            rw [hKeq] at this; omega
          exact hp_deg J hJ hwJ
        · rfl
      rw [hinner0, z3Mul_zero]
    · rfl
  · -- Agreement on `S`: `evalPoly n q x = evalPoly n c x = f x`
    intro x hx
    have hx_all : x ∈ allVecs n := hS_sub x hx
    have hxlen : x.length = n := (mem_allVecs_iff n x).mp hx_all
    rw [← hc x hx_all]
    unfold evalPoly
    -- Split `evalPoly n q x` into low part + high part
    have hq_split : sumZ3 (allVecs n) (fun K => q K ⊠ monom K x) =
        sumZ3 (allVecs n) (fun K => (if weight K ≤ n / 2 then c K else 0) ⊠ monom K x) ⊞
        sumZ3 (allVecs n) (fun K =>
          sumZ3 (allVecs n) (fun I =>
            if n / 2 < weight I then
              c I ⊠ sumZ3 (allVecs n) (fun J => if vXor J (vCompl I) == K then p J else 0)
            else 0) ⊠ monom K x) := by
      rw [← sumZ3_add]
      exact sumZ3_congr _ _ _ (fun K _ => z3Add_mul ..)
    rw [hq_split]
    -- Simplify the high part by swapping sums over `K`, `I`, `J`
    have hhigh :
        sumZ3 (allVecs n) (fun K =>
          sumZ3 (allVecs n) (fun I =>
            if n / 2 < weight I then
              c I ⊠ sumZ3 (allVecs n) (fun J => if vXor J (vCompl I) == K then p J else 0)
            else 0) ⊠ monom K x) =
        sumZ3 (allVecs n) (fun I => (if n / 2 < weight I then c I else 0) ⊠ monom I x) := by
      have hstep1 :
          sumZ3 (allVecs n) (fun K =>
            sumZ3 (allVecs n) (fun I =>
              if n / 2 < weight I then
                c I ⊠ sumZ3 (allVecs n) (fun J => if vXor J (vCompl I) == K then p J else 0)
              else 0) ⊠ monom K x) =
          sumZ3 (allVecs n) (fun I =>
            sumZ3 (allVecs n) (fun K =>
              (if n / 2 < weight I then
                c I ⊠ sumZ3 (allVecs n) (fun J => if vXor J (vCompl I) == K then p J else 0)
              else 0) ⊠ monom K x)) := by
        rw [← sumZ3_swap]
        exact sumZ3_congr _ _ _ (fun K _ => (sumZ3_mul_right ..).symm)
      rw [hstep1]
      apply sumZ3_congr
      intro I hI
      by_cases hIgt : n / 2 < weight I
      · simp only [hIgt, ↓reduceIte]
        have hIlen : I.length = n := (mem_allVecs_iff n I).mp hI
        have hclen : (vCompl I).length = n := by rw [vCompl_length, hIlen]
        have hpull : sumZ3 (allVecs n) (fun K =>
            (c I ⊠ sumZ3 (allVecs n) (fun J => if vXor J (vCompl I) == K then p J else 0)) ⊠ monom K x) =
            c I ⊠ sumZ3 (allVecs n) (fun J =>
              sumZ3 (allVecs n) (fun K => (if vXor J (vCompl I) == K then p J else 0) ⊠ monom K x)) := by
          have h2 : sumZ3 (allVecs n) (fun K =>
              (c I ⊠ sumZ3 (allVecs n) (fun J => if vXor J (vCompl I) == K then p J else 0)) ⊠ monom K x) =
              sumZ3 (allVecs n) (fun K =>
                c I ⊠ (sumZ3 (allVecs n) (fun J => if vXor J (vCompl I) == K then p J else 0) ⊠ monom K x)) :=
            sumZ3_congr _ _ _ (fun K _ => z3Mul_assoc ..)
          rw [h2, sumZ3_mul_left]
          congr 1
          rw [← sumZ3_swap]
          exact sumZ3_congr _ _ _ (fun K _ => (sumZ3_mul_right ..).symm)
        rw [hpull]
        -- For each `J ∈ allVecs n`, the unique `K = vXor J (vCompl I)` contributes `p J ⊠ monom (vXor J (vCompl I)) x`
        have hpickK : ∀ J ∈ allVecs n,
            sumZ3 (allVecs n) (fun K => (if vXor J (vCompl I) == K then p J else 0) ⊠ monom K x) =
              p J ⊠ (monom J x ⊠ monom (vCompl I) x) := by
          intro J hJ
          have hJlen : J.length = n := (mem_allVecs_iff n J).mp hJ
          let target := vXor J (vCompl I)
          have htmem : target ∈ allVecs n := (mem_allVecs_iff n target).mpr (by
            dsimp [target]; rw [vXor_length J (vCompl I) (by omega), hJlen])
          have hpick : ∀ (ls : List (List Bool)), ls.Nodup → target ∈ ls →
              sumZ3 ls (fun K => (if target == K then p J else 0) ⊠ monom K x) = p J ⊠ monom target x := by
            intro ls
            induction ls with
            | nil => intro _ h; cases h
            | cons y ys ihy =>
              intro hnd hmem
              obtain ⟨hny, hnd'⟩ := List.nodup_cons.mp hnd
              rw [sumZ3_cons]
              by_cases hty : target = y
              · subst hty
                have hz : sumZ3 ys (fun K => (if target == K then p J else 0) ⊠ monom K x) = 0 := by
                  refine Eq.trans (sumZ3_congr ys _ (fun _ => 0) ?_) (sumZ3_zero ys)
                  intro K hK
                  have hne : target ≠ K := fun h => hny (h ▸ hK)
                  simp [beq_false_of_ne hne, z3Zero_mul]
                simp only [beq_self_eq_true, ↓reduceIte]
                rw [hz, z3Add_zero]
              · have hmem' : target ∈ ys := by
                  rcases List.mem_cons.mp hmem with rfl | hm
                  · exact absurd rfl hty
                  · exact hm
                simp only [beq_false_of_ne hty, Bool.false_eq_true, ↓reduceIte, z3Zero_mul, z3Zero_add]
                exact ihy hnd' hmem'
          rw [hpick (allVecs n) (allVecs_nodup n) htmem]
          rw [monom_mul J (vCompl I) x (by omega) (by omega)]
        rw [sumZ3_congr (allVecs n) _ _ hpickK]
        have hfact : sumZ3 (allVecs n) (fun J => p J ⊠ (monom J x ⊠ monom (vCompl I) x)) =
            evalPoly n p x ⊠ monom (vCompl I) x := by
          unfold evalPoly
          rw [← sumZ3_mul_right]
          exact sumZ3_congr _ _ _ (fun J _ => (z3Mul_assoc ..).symm)
        rw [hfact, hagree x hx, ← monom_eq_parity_mul_compl I x (by omega)]
      · simp only [hIgt, ↓reduceIte, z3Zero_mul]
        exact sumZ3_zero (allVecs n)
    rw [hhigh, ← sumZ3_add]
    apply sumZ3_congr
    intro I _
    by_cases hle : weight I ≤ n / 2
    · have hngt : ¬ (n / 2 < weight I) := by omega
      simp [hle, hngt, z3Zero_mul, z3Add_zero]
    · have hgt : n / 2 < weight I := by omega
      simp [hle, hgt, z3Zero_mul, z3Zero_add]

/-! ## Section 4: Counting Bound & Smolensky's Theorem -/

/-- Number of multilinear monomials of degree `≤ D` in `n` variables (`∑_{k ≤ D} C(n, k)`). -/
def lowDegMonoms (n D : Nat) : List (List Bool) :=
  (allVecs n).filter (fun I => weight I ≤ D)

def monomCount (n D : Nat) : Nat :=
  (lowDegMonoms n D).length

/-- All functions from a finite list `dom` to `Z3`, represented as value lists of length `dom.length`. -/
def allZ3Tuples : Nat → List (List Z3)
  | 0 => [[]]
  | m + 1 =>
    (allZ3Tuples m).map ((0 : Z3) :: ·) ++
    (allZ3Tuples m).map ((1 : Z3) :: ·) ++
    (allZ3Tuples m).map ((2 : Z3) :: ·)

theorem allZ3Tuples_length (m : Nat) : (allZ3Tuples m).length = 3 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [allZ3Tuples, ih, Nat.pow_succ]
    omega

theorem allZ3Tuples_nodup (m : Nat) : (allZ3Tuples m).Nodup := by
  induction m with
  | zero => simp [allZ3Tuples]
  | succ m ih =>
    simp only [allZ3Tuples]
    have h0 : ((allZ3Tuples m).map ((0 : Z3) :: ·)).Nodup :=
      List.Pairwise.map ((0 : Z3) :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) ih
    have h1 : ((allZ3Tuples m).map ((1 : Z3) :: ·)).Nodup :=
      List.Pairwise.map ((1 : Z3) :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) ih
    have h2 : ((allZ3Tuples m).map ((2 : Z3) :: ·)).Nodup :=
      List.Pairwise.map ((2 : Z3) :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) ih
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨h0, h1, ?_⟩, h2, ?_⟩
    · intro x hx y hy heq
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      cases heq
    · intro x hx y hy heq
      rcases List.mem_append.mp hx with hx0 | hx1
      · rcases List.mem_map.mp hx0 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
        cases heq
      · rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
        cases heq

theorem mem_allZ3Tuples_iff (m : Nat) (t : List Z3) : t ∈ allZ3Tuples m ↔ t.length = m := by
  induction m generalizing t with
  | zero => simp [allZ3Tuples]
  | succ m ih =>
    simp only [allZ3Tuples, List.mem_append, List.mem_map]
    constructor
    · rintro ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen
      cases t with
      | nil => simp at hlen
      | cons z u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hu := (ih u).mpr hlen
        rcases z with ⟨z, hz⟩
        match z, hz with
        | 0, _ => left; left; exact ⟨u, hu, rfl⟩
        | 1, _ => left; right; exact ⟨u, hu, rfl⟩
        | 2, _ => right; exact ⟨u, hu, rfl⟩

/-- Pigeonhole counting: if `f : α → β` maps `A` onto every element of a nodup list `B`,
    then `B.length ≤ A.length`. -/
private theorem length_le_of_surj {α β : Type} [DecidableEq β]
    (A : List α) (B : List β) (hnd : B.Nodup) (f : α → β)
    (hsurj : ∀ b ∈ B, ∃ a ∈ A, f a = b) : B.length ≤ A.length := by
  have hsub : ∀ b ∈ B, b ∈ A.map f := by
    intro b hb
    rcases hsurj b hb with ⟨a, ha, rfl⟩
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  -- Induction on B using `List.erase` on `A.map f`
  have hgen : ∀ (L₁ L₂ : List β), L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length := by
    intro L₁
    induction L₁ with
    | nil => intro _ _ _; simp
    | cons x xs ih =>
      intro L₂ hnd₁ hsub₁
      obtain ⟨hxnot, hndxs⟩ := List.nodup_cons.mp hnd₁
      have hx2 : x ∈ L₂ := hsub₁ x (List.mem_cons_self ..)
      have hsub' : ∀ y ∈ xs, y ∈ L₂.erase x := by
        intro y hy
        have hne : y ≠ x := fun h => hxnot (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub₁ y (List.mem_cons_of_mem _ hy))
      have hlen_erase : (L₂.erase x).length + 1 = L₂.length := by
        rw [List.length_erase_of_mem hx2]
        have hpos : 0 < L₂.length := List.length_pos_of_mem hx2
        omega
      have hle := ih (L₂.erase x) hndxs hsub'
      simp only [List.length_cons]
      omega
  have := hgen B (A.map f) hnd hsub
  rwa [List.length_map] at this

/-- Lookup table decoding a `Z3`-tuple indexed by `dom` back to a function `List Bool → Z3`. -/
def tupleToFn (dom : List (List Bool)) (vals : List Z3) (I : List Bool) : Z3 :=
  match dom, vals with
  | d :: ds, v :: vs => if I == d then v else tupleToFn ds vs I
  | _, _ => 0

private theorem tupleToFn_eq_of_mem (dom : List (List Bool)) (hnd : dom.Nodup)
    (c : List Bool → Z3) (I : List Bool) :
    tupleToFn dom (dom.map c) I = if I ∈ dom then c I else 0 := by
  induction dom with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, tupleToFn]
    by_cases hId : I = d
    · subst hId; simp
    · simp only [beq_false_of_ne hId, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hId, false_or]
      exact ih hnd'

private theorem three_pow_le_cancel {a b : Nat} (h : 3 ^ a ≤ 3 ^ b) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hlt : b < a := by omega
  have : 3 ^ b < 3 ^ a := Nat.pow_lt_pow_right (by decide) hlt
  omega

/-- **Smolensky's Agreement Upper Bound (1987)**:
    Every multilinear polynomial `p` of degree `≤ d` over $\mathbb{F}_3$ agrees with
    `PARITY_n` on at most `monomCount n (n / 2 + d)` inputs! -/
theorem smolensky_agreement_bound (n d : Nat) (p : List Bool → Z3)
    (hp_deg : HasDegLe n d p) (S : List (List Bool)) (hS_nd : S.Nodup)
    (hS_sub : ∀ x ∈ S, x ∈ allVecs n)
    (hagree : ∀ x ∈ S, evalPoly n p x = paritySign x) :
    S.length ≤ monomCount n (n / 2 + d) := by
  let D := n / 2 + d
  let M := lowDegMonoms n D
  have hM_nd : M.Nodup := (allVecs_nodup n).filter _
  -- Map each coefficient tuple `t ∈ allZ3Tuples M.length` to the evaluation tuple on `S`
  let evalOnS : List Z3 → List Z3 := fun t => S.map (evalPoly n (tupleToFn M t))
  -- Show `evalOnS` is surjective onto `allZ3Tuples S.length`
  have hsurj : ∀ u ∈ allZ3Tuples S.length, ∃ t ∈ allZ3Tuples M.length, evalOnS t = u := by
    intro u hu
    have hulen : u.length = S.length := (mem_allZ3Tuples_iff S.length u).mp hu
    let f : List Bool → Z3 := tupleToFn S u
    have hf_eq : S.map f = u := by
      have hgen : ∀ (ds : List (List Bool)) (vs : List Z3),
          ds.Nodup → vs.length = ds.length → ds.map (tupleToFn ds vs) = vs := by
        intro ds
        induction ds with
        | nil => intro vs _ hl; cases vs <;> simp_all
        | cons a as ih =>
          intro vs hnd hl
          cases vs with
          | nil => simp at hl
          | cons v vs' =>
            obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
            simp only [List.map_cons, tupleToFn, beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
            have hcongr : as.map (fun I => if I == a then v else tupleToFn as vs' I) =
                as.map (tupleToFn as vs') := by
              apply List.map_congr_left
              intro I hI
              have hne : I ≠ a := fun h => hanot (h ▸ hI)
              simp [beq_false_of_ne hne]
            rw [hcongr]
            exact ih vs' hnd' (by simp at hl; omega)
      exact hgen S u hS_nd hulen
    obtain ⟨q, hq_deg, hq_agree⟩ := smolensky_degree_reduction n d p hp_deg S hS_sub hagree f
    let t := M.map q
    refine ⟨t, (mem_allZ3Tuples_iff M.length t).mpr (by simp [t]), ?_⟩
    -- Prove `evalPoly n (tupleToFn M t) x = evalPoly n q x = f x` on `S`
    have hcoeff_eq : ∀ I ∈ allVecs n, tupleToFn M t I = q I := by
      intro I hI
      rw [tupleToFn_eq_of_mem M hM_nd q I]
      by_cases hw : weight I ≤ D
      · have hImem : I ∈ M := List.mem_filter.mpr ⟨hI, decide_eq_true hw⟩
        simp [hImem]
      · have hImem : I ∉ M := by
          intro h; have := of_decide_eq_true (List.mem_filter.mp h).2; omega
        simp [hImem, (hq_deg I hI (by omega)).symm]
    dsimp only [evalOnS]
    rw [← hf_eq]
    apply List.map_congr_left
    intro x hx
    rw [← hq_agree x hx]
    unfold evalPoly
    exact sumZ3_congr (allVecs n) _ _ (fun I hI => by rw [hcoeff_eq I hI])
  have hcard := length_le_of_surj (allZ3Tuples M.length) (allZ3Tuples S.length)
    (allZ3Tuples_nodup S.length) evalOnS hsurj
  rw [allZ3Tuples_length, allZ3Tuples_length] at hcard
  exact three_pow_le_cancel hcard

/-! ## Section 5: Probabilistic Polynomial Averaging & PARITY ∉ AC⁰ -/

/-- Sum of `Nat` values over a list. -/
def sumNat {α : Type} (ls : List α) (f : α → Nat) : Nat :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_sumNat_shift {α : Type} (ls : List α) (f : α → Nat) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + sumNat ls f := by
  induction ls generalizing init with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]; omega

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  simp only [sumNat, List.foldl_cons, Nat.zero_add]
  exact foldl_sumNat_shift xs f (f x)

theorem sumNat_le {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x ≤ g x) :
    sumNat ls f ≤ sumNat ls g := by
  induction ls with
  | nil => simp [sumNat]
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumNat_const {α : Type} (ls : List α) (c : Nat) :
    sumNat ls (fun _ => c) = ls.length * c := by
  induction ls with
  | nil => simp [sumNat]
  | cons _ xs ih =>
    rw [sumNat_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem sumNat_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat xs (fun x => sumNat ys (fun y => f x y)) =
    sumNat ys (fun y => sumNat xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = sumNat ys (fun _ => 0)
    symm
    induction ys with
    | nil => rfl
    | cons _ ys' ihy => rw [sumNat_cons, Nat.zero_add]; exact ihy
  | cons x xs ih =>
    rw [sumNat_cons, ih]
    have hadd : ∀ (zs : List β) (g₁ g₂ : β → Nat),
        sumNat zs (fun z => g₁ z + g₂ z) = sumNat zs g₁ + sumNat zs g₂ := by
      intro zs g₁ g₂
      induction zs with
      | nil => rfl
      | cons z zs' ihz => rw [sumNat_cons, sumNat_cons, sumNat_cons, ihz]; omega
    have hrew : ∀ (zs : List β), sumNat zs (fun y => sumNat (x :: xs) (fun a => f a y)) =
        sumNat zs (fun y => f x y + sumNat xs (fun a => f a y)) := by
      intro zs
      induction zs with
      | nil => rfl
      | cons y ys' ihy => rw [sumNat_cons, sumNat_cons, sumNat_cons, ihy]
    rw [hrew ys, hadd]

theorem exists_ge_average {α : Type} (ls : List α) (hne : ls ≠ []) (f : α → Nat) (B : Nat)
    (h : B < sumNat ls f) :
    ∃ a ∈ ls, B < ls.length * f a := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ a ∈ ls, ls.length * f a ≤ B := by
    intro a ha
    apply Classical.byContradiction
    intro hgt
    exact hno ⟨a, ha, by omega⟩
  have hmul : ls.length * sumNat ls f ≤ ls.length * B := by
    have hdist : ∀ (c : Nat) (zs : List α), c * sumNat zs f = sumNat zs (fun a => c * f a) := by
      intro c zs
      induction zs with
      | nil => simp [sumNat]
      | cons y ys ihy => rw [sumNat_cons, sumNat_cons, Nat.mul_add, ihy]
    rw [hdist ls.length ls]
    calc sumNat ls (fun a => ls.length * f a)
        ≤ sumNat ls (fun _ => B) := sumNat_le ls _ _ hall
      _ = ls.length * B := sumNat_const ls B
  have hpos : 0 < ls.length := List.length_pos_iff.mpr hne
  have := Nat.le_of_mul_le_mul_left hmul hpos
  omega

/-- A randomized degree-`d` $\mathbb{F}_3$-polynomial family approximating `fn` with
    pointwise agreement rate `> (num / Ω.length)` on every `x ∈ allVecs n`. -/
structure RandPolyApprox (n d : Nat) (fn : List Bool → Z3) where
  Ω : List Nat
  Ω_nonempty : Ω ≠ []
  poly : Nat → List Bool → Z3
  deg_le : ∀ r ∈ Ω, HasDegLe n d (poly r)
  minAgreeCount : Nat
  pointwise_agree : ∀ x ∈ allVecs n,
    minAgreeCount ≤ sumNat Ω (fun r => if evalPoly n (poly r) x == fn x then 1 else 0)

/-- **$\mathrm{PARITY} \notin \mathbf{AC}^0$ (Razborov–Smolensky Lower Bound)**:
    If a Boolean function `fn` admits a randomized degree-$d$ $\mathbb{F}_3$-polynomial
    approximation with pointwise agreement count `minAgreeCount` satisfying
    `Ω.length * monomCount n (n / 2 + d) < 2^n * minAgreeCount`, then `fn`
    **cannot** agree with `paritySign` on `{0, 1}^n`! -/
theorem parity_not_in_ac0 (n d : Nat) (fn : List Bool → Z3)
    (approx : RandPolyApprox n d fn)
    (hgap : approx.Ω.length * monomCount n (n / 2 + d) < 2 ^ n * approx.minAgreeCount) :
    ¬ (∀ x ∈ allVecs n, fn x = paritySign x) := by
  intro hfn_parity
  -- Double count total agreements over `(r, x) ∈ Ω × allVecs n`
  have htot : 2 ^ n * approx.minAgreeCount ≤
      sumNat approx.Ω (fun r =>
        sumNat (allVecs n) (fun x => if evalPoly n (approx.poly r) x == paritySign x then 1 else 0)) := by
    rw [sumNat_swap]
    calc 2 ^ n * approx.minAgreeCount
        = (allVecs n).length * approx.minAgreeCount := by rw [allVecs_length]
      _ = sumNat (allVecs n) (fun _ => approx.minAgreeCount) := (sumNat_const ..).symm
      _ ≤ sumNat (allVecs n) (fun x =>
            sumNat approx.Ω (fun r => if evalPoly n (approx.poly r) x == paritySign x then 1 else 0)) := by
          apply sumNat_le
          intro x hx
          have hp := approx.pointwise_agree x hx
          rw [hfn_parity x hx] at hp
          exact hp
  have hstrict : approx.Ω.length * monomCount n (n / 2 + d) <
      sumNat approx.Ω (fun r =>
        sumNat (allVecs n) (fun x => if evalPoly n (approx.poly r) x == paritySign x then 1 else 0)) :=
    Nat.lt_of_lt_of_le hgap htot
  obtain ⟨r, hr, hbest⟩ := exists_ge_average approx.Ω approx.Ω_nonempty
    (fun r => sumNat (allVecs n) (fun x => if evalPoly n (approx.poly r) x == paritySign x then 1 else 0))
    (approx.Ω.length * monomCount n (n / 2 + d)) hstrict
  have hpos : 0 < approx.Ω.length := List.length_pos_iff.mpr approx.Ω_nonempty
  have hgt : monomCount n (n / 2 + d) <
      sumNat (allVecs n) (fun x => if evalPoly n (approx.poly r) x == paritySign x then 1 else 0) :=
    Nat.lt_of_mul_lt_mul_left hbest
  -- Convert `sumNat` of indicator into `S.length` for `S = filter`
  let S := (allVecs n).filter (fun x => evalPoly n (approx.poly r) x == paritySign x)
  have hS_len : S.length =
      sumNat (allVecs n) (fun x => if evalPoly n (approx.poly r) x == paritySign x then 1 else 0) := by
    dsimp [S]
    induction allVecs n with
    | nil => rfl
    | cons y ys ihy =>
      rw [List.filter_cons, sumNat_cons]
      cases (evalPoly n (approx.poly r) y == paritySign y) <;> simp [ihy] <;> omega
  have hbound := smolensky_agreement_bound n d (approx.poly r) (approx.deg_le r hr) S
    ((allVecs_nodup n).filter _)
    (fun x hx => (List.mem_filter.mp hx).1)
    (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
  omega

end ComplexityTheory.ParityNotInAC0

#print axioms ComplexityTheory.ParityNotInAC0.monom_eq_parity_mul_compl
#print axioms ComplexityTheory.ParityNotInAC0.every_fn_is_poly
#print axioms ComplexityTheory.ParityNotInAC0.smolensky_degree_reduction
#print axioms ComplexityTheory.ParityNotInAC0.smolensky_agreement_bound
#print axioms ComplexityTheory.ParityNotInAC0.parity_not_in_ac0
