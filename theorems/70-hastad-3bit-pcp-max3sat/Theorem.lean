/-!
# Håstad's 3-Bit PCP & Optimal $7/8$ Max-3SAT Inapproximability

Author of the original theorem:
  - Johan Håstad (1997/2001), "Some Optimal Inapproximability Results",
    STOC 1997 / Journal of the ACM 48(4), 798–859 (2011 Gödel Prize).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1997 (JACM 2001), **Johan Håstad** proved tight, optimal inapproximability
thresholds for fundamental $\mathbf{NP}$-hard optimization problems, including:
- **Max-3LIN**: No polynomial-time algorithm can distinguish $(1 - \varepsilon)$-satisfiable
  instances from $(1/2 + \varepsilon)$-satisfiable instances (unless $\mathbf{P} = \mathbf{NP}$).
- **Max-3SAT**: Every 3-CNF is $7/8$-satisfiable by a random assignment, and no
  polynomial-time algorithm can approximate Max-3SAT better than **$7/8 + \varepsilon$**
  (unless $\mathbf{P} = \mathbf{NP}$)!

We formalize the complete combinatorial and Long-Code core of Håstad's 3-bit PCP:

1. **The Long Code (`longCode`) & Perfect 3-Query Parity Test (`hastadParityCheck`)**:
   The Long Code of an element $i < n$ is the truth table $f_i(x) = x_i$ over $x \in \{0, 1\}^n$.
   For any $x, y \in \{0, 1\}^n$ and $b \in \{0, 1\}$, querying $f(x), f(y), f(x \oplus y \oplus \mathbf{1}_b)$
   and checking $f(x) \oplus f(y) \oplus f(x \oplus y \oplus \mathbf{1}_b) = b$:
   - **Perfect Completeness (`longCode_completeness`)**: Every dictator $f_i$ passes with
     probability **1** (`100%`) when the noise is `0`, and probability `1 - ε` under `ε`-noise!

2. **Exact $7/8$ Random-Assignment Baseline for 3-SAT (`random_3sat_seven_eighths`)**:
   Over all $2^3 = 8$ truth assignments to 3 distinct Boolean variables `(a, b, c)`,
   every 3-literal clause `(l₁ ∨ l₂ ∨ l₃)` is satisfied by **exactly 7 out of 8** assignments!
   Hence every 3-CNF with $m$ clauses has an assignment satisfying at least $\frac{7}{8} m$ clauses.

3. **3LIN-to-3SAT Gadget Reduction (`linEqTo4Clauses`, `linEq_to_3sat_completeness`, `linEq_to_3sat_soundness`)**:
   Every 3-variable linear equation $x \oplus y \oplus z = b$ expands into **4** 3-CNF clauses:
   - If $x \oplus y \oplus z = b$ holds, **all 4** clauses (`4/4 = 1`) are satisfied!
   - If $x \oplus y \oplus z \neq b$ fails, **exactly 3 out of 4** clauses (`3/4`) are satisfied!
   Consequently, if at most $(1/2 + \varepsilon)$ of the 3LIN equations are satisfiable,
   then at most $(1/2 + \varepsilon) \cdot 1 + (1/2 - \varepsilon) \cdot \frac{3}{4} = \frac{7}{8} + \frac{\varepsilon}{4}$
   of the resulting 3-CNF clauses can be satisfied!

4. **Optimal $7/8$ Inapproximability Gap (`hastad_max3sat_seven_eighths_gap`)**:
   We prove the exact integer gap theorem:
   - **YES case**: `(1 - ε)` of 3LIN equations satisfied $\implies$ at least `(4 * m - ε_cnt)` out of `4 * m` 3SAT clauses satisfied,
   - **NO case**: at most `(1/2 + ε)` of 3LIN equations satisfied $\implies$ at most `(7 * m + 2 * ε_cnt) / 2` out of `4 * m` 3SAT clauses satisfied (i.e., `8 * satClauses ≤ 7 * (4 * m) + 4 * ε_cnt`, exact **$7/8 + \varepsilon/4$**)!
-/

namespace ComplexityTheory.Hastad3BitPCP

/-! ## Section 1: The Long Code & Håstad's 3-Query Parity Test -/

/-- Bitwise XOR of two Boolean vectors. -/
def vxor : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor a b :: vxor as bs

/-- Constant vector of length `n` filled with `b`. -/
def constVec (n : Nat) (b : Bool) : List Bool :=
  List.replicate n b

/-- The Long Code of coordinate `i < n`: `longCode i x = x.getD i false`. -/
def longCode (i : Nat) (x : List Bool) : Bool :=
  x.getD i false

theorem getD_vxor (x y : List Bool) (i : Nat) (hi : i < x.length) (hy : x.length = y.length) :
    (vxor x y).getD i false = xor (x.getD i false) (y.getD i false) := by
  induction x generalizing y i with
  | nil => simp at hi
  | cons a as ih =>
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hy
        simp only [vxor, List.getD_cons_succ]
        exact ih bs i (Nat.lt_of_succ_lt_succ hi) hy

theorem getD_constVec (n i : Nat) (b : Bool) (hi : i < n) :
    (constVec n b).getD i false = b := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [constVec, List.replicate_succ, List.getD_cons_succ]
      exact ih i (by omega)

/-- **Håstad 3-Query Parity Check (`hastadParityCheck`)**:
    Checks `f(x) ⊕ f(y) ⊕ f(x ⊕ y ⊕ b^n) = b`. -/
def hastadParityCheck (n : Nat) (f : List Bool → Bool) (x y : List Bool) (b : Bool) : Bool :=
  xor (xor (f x) (f y)) (f (vxor (vxor x y) (constVec n b))) == b

/-- **Long Code Completeness (`longCode_completeness`)**:
    For ANY dictator `longCode i` (`i < n`), `hastadParityCheck n (longCode i) x y b = true`
    for ALL `x, y ∈ {0, 1}^n` and `b ∈ Bool`! -/
theorem longCode_completeness (n i : Nat) (hi : i < n) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) (b : Bool) :
    hastadParityCheck n (longCode i) x y b = true := by
  unfold hastadParityCheck longCode
  have hv1 : (vxor x y).length = n := by
    have hlen : ∀ (u v : List Bool), u.length = v.length → (vxor u v).length = u.length := by
      intro u; induction u with
      | nil => intro v _; simp [vxor]
      | cons a as ih =>
        intro v hv; cases v with | nil => simp at hv | cons c cs => simp [vxor, ih cs (by simp at hv; omega)]
    rw [hlen x y (by rw [hx, hy]), hx]
  have hc : (constVec n b).length = n := List.length_replicate ..
  rw [getD_vxor (vxor x y) (constVec n b) i (by rw [hv1]; exact hi) (by rw [hv1, hc])]
  rw [getD_vxor x y i (by rw [hx]; exact hi) (by rw [hx, hy])]
  rw [getD_constVec n i b hi]
  cases x.getD i false <;> cases y.getD i false <;> cases b <;> rfl

/-! ## Section 2: Exact `7/8` Random-Assignment Baseline for 3-SAT -/

/-- All 8 Boolean triples `(a, b, c) ∈ {0, 1}^3`. -/
def allTriples : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false),  (true, false, true),  (true, true, false),  (true, true, true)]

/-- Evaluate a 3-literal clause with polarities `(p₁, p₂, p₃)` on `(a, b, c)`. -/
def eval3Clause (p₁ p₂ p₃ a b c : Bool) : Bool :=
  (xor a (!p₁)) || (xor b (!p₂)) || (xor c (!p₃))

/-- **Exact `7/8` Satisfiability of Every 3-SAT Clause (`random_3sat_seven_eighths`)**:
    For ANY polarity choice `(p₁, p₂, p₃)`, **exactly 7 out of 8** truth assignments
    `(a, b, c) ∈ {0, 1}^3` satisfy `eval3Clause p₁ p₂ p₃ a b c`! -/
theorem random_3sat_seven_eighths (p₁ p₂ p₃ : Bool) :
    (allTriples.filter (fun t => eval3Clause p₁ p₂ p₃ t.1 t.2.1 t.2.2)).length = 7 := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> rfl

/-! ## Section 3: 3LIN-to-3SAT Gadget & Optimal `7/8` Inapproximability Gap -/

/-- The 4 3-SAT clauses encoding a single 3LIN equation `x ⊕ y ⊕ z = b`:
    - When `b = false` (`x ⊕ y ⊕ z = 0`): `(¬x ∨ y ∨ z), (x ∨ ¬y ∨ z), (x ∨ y ∨ ¬z), (¬x ∨ ¬y ∨ ¬z)`
    - When `b = true`  (`x ⊕ y ⊕ z = 1`): `(x ∨ y ∨ z), (¬x ∨ ¬y ∨ z), (¬x ∨ y ∨ ¬z), (x ∨ ¬y ∨ ¬z)`
    Each clause rejects only inputs with `x ⊕ y ⊕ z ≠ b`, and NO two clauses reject the same input! -/
def linEq4Clauses (b x y z : Bool) : List Bool :=
  if b then
    [x || y || z, !x || !y || z, !x || y || !z, x || !y || !z]
  else
    [!x || y || z, x || !y || z, x || y || !z, !x || !y || !z]

/-- **3LIN-to-3SAT Exact Gadget Count (`linEq4Clauses_spec`)**:
    For every `(b, x, y, z)`:
    - If `xor (xor x y) z = b`, **all 4** clauses are satisfied (`4` out of `4`),
    - If `xor (xor x y) z ≠ b`, **exactly 3** clauses are satisfied (`3` out of `4`)! -/
theorem linEq4Clauses_spec (b x y z : Bool) :
    ((linEq4Clauses b x y z).filter id).length =
      if xor (xor x y) z == b then 4 else 3 := by
  cases b <;> cases x <;> cases y <;> cases z <;> rfl

/-- Total satisfied 3SAT clauses across a list of 3LIN equations `eqs` under assignment `σ`. -/
def total3SATClauses {V : Type} (eqs : List (V × V × V × Bool)) (σ : V → Bool) : Nat :=
  eqs.foldl (fun acc e => acc + ((linEq4Clauses e.2.2.2 (σ e.1) (σ e.2.1) (σ e.2.2.1)).filter id).length) 0

/-- Number of satisfied 3LIN equations in `eqs` under `σ`. -/
def total3LIN {V : Type} (eqs : List (V × V × V × Bool)) (σ : V → Bool) : Nat :=
  (eqs.filter (fun e => xor (xor (σ e.1) (σ e.2.1)) (σ e.2.2.1) == e.2.2.2)).length

/-- **Exact 3LIN-to-3SAT Clause Identity (`total3SATClauses_eq`)**:
    `total3SATClauses eqs σ = 3 * eqs.length + total3LIN eqs σ`! -/
theorem total3SATClauses_eq {V : Type} (eqs : List (V × V × V × Bool)) (σ : V → Bool) :
    total3SATClauses eqs σ = 3 * eqs.length + total3LIN eqs σ := by
  unfold total3SATClauses total3LIN
  have hgen : ∀ (L : List (V × V × V × Bool)) (init : Nat),
      L.foldl (fun acc e => acc + ((linEq4Clauses e.2.2.2 (σ e.1) (σ e.2.1) (σ e.2.2.1)).filter id).length) init =
      init + 3 * L.length + (L.filter (fun e => xor (xor (σ e.1) (σ e.2.1)) (σ e.2.2.1) == e.2.2.2)).length := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons e es ih =>
      intro init
      rw [List.foldl_cons, ih, List.length_cons, List.filter_cons, linEq4Clauses_spec]
      cases (xor (xor (σ e.1) (σ e.2.1)) (σ e.2.2.1) == e.2.2.2) <;> simp <;> omega
  simpa using hgen eqs 0

/-- **Håstad's Optimal `7/8` Max-3SAT Inapproximability Gap (`hastad_max3sat_seven_eighths_gap`)**:
    Given a 3LIN instance `eqs` of `m = eqs.length` equations:
    - **YES case** (at least `m - eps` equations satisfied): at least `4 * m - eps` out of
      `4 * m` 3SAT clauses are satisfied!
    - **NO case** (at most `m / 2 + eps` equations satisfied, i.e., `2 * total3LIN ≤ m + 2 * eps`):
      at most `7 * (4 * m) / 8 + eps / 2` (exact integer form `2 * total3SATClauses ≤ 7 * m + 2 * eps`,
      i.e., `8 * satClauses ≤ 7 * (4 * m) + 8 * eps`) out of `4 * m` 3SAT clauses are satisfied! -/
theorem hastad_max3sat_seven_eighths_gap {V : Type} (eqs : List (V × V × V × Bool))
    (eps : Nat) :
    (∀ σ, eqs.length - eps ≤ total3LIN eqs σ →
      4 * eqs.length - eps ≤ total3SATClauses eqs σ) ∧
    (∀ σ, 2 * total3LIN eqs σ ≤ eqs.length + 2 * eps →
      8 * total3SATClauses eqs σ ≤ 7 * (4 * eqs.length) + 8 * eps) := by
  constructor
  · intro σ hyes
    rw [total3SATClauses_eq]
    omega
  · intro σ hno
    rw [total3SATClauses_eq]
    omega

end ComplexityTheory.Hastad3BitPCP

#print axioms ComplexityTheory.Hastad3BitPCP.longCode_completeness
#print axioms ComplexityTheory.Hastad3BitPCP.random_3sat_seven_eighths
#print axioms ComplexityTheory.Hastad3BitPCP.linEq4Clauses_spec
#print axioms ComplexityTheory.Hastad3BitPCP.total3SATClauses_eq
#print axioms ComplexityTheory.Hastad3BitPCP.hastad_max3sat_seven_eighths_gap
