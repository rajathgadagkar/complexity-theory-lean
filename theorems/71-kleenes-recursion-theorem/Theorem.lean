/-!
# Kleene's Recursion Theorem (Second Recursion Theorem)

Author of the original theorem:
  - Stephen Cole Kleene (1938), "On Notation for Ordinal Numbers",
    Journal of Symbolic Logic 3(4), 150–155.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1938, **Stephen Cole Kleene** proved the **Second Recursion Theorem** (Kleene's
Fixed-Point Theorem): in any Turing-complete computability model, **every total
computable transformation `f` of program source code has a semantic fixed point `e`**
such that `e` and `f e` compute the exact same partial function:
$$\forall x,\quad \varphi_e(x) \simeq \varphi_{f(e)}(x).$$
Intuitively, a program can obtain its own source code and pass it to any computable
function `f`! This immediately yields **quines** (self-reproducing programs),
**virus/self-replication theory**, and an effortless 4-line proof of **Rice's Theorem**.

We formalize Kleene's Recursion Theorem and its classic corollaries **100% constructively**
(**zero `Classical.choice`**, **zero custom axioms**):

1. **Computability Model with Self-Application (`KleeneModel`)**:
   - `Code`, `Input`, `Output`, and `eval : Code → Input → Option Output`.
   - `evalCode : Code → Code → Option Code` (universal self-evaluation on program codes).
   - `d : Code → Code`: Kleene's diagonalizer (`d w` runs `w` on `w` to get a code `q`,
     and then executes `q` on the input `x`).
   - `TotalComputable f`: `f : Code → Code` is realized by a program `p` that computes
     `w ↦ f (d w)` (`∀ w, evalCode p w = some (f (d w))`).

2. **Kleene's Recursion Theorem (`kleene_recursion_theorem`)**:
   For every total computable `f : Code → Code`, setting `e := d p` gives:
   `∀ x, eval e x = eval (f e) x`!

3. **Constructive Quine Existence (`quine_exists`)**:
   If `constProg : Code → Code` produces a program outputting its argument
   (`∀ c x, eval (constProg c) x = some (toOut c)`), then there exists a **quine** `q`
   that outputs its own source code (`∀ x, eval q x = some (toOut q)`)!

4. **Fixed-Point Proof of Rice's Theorem (`rice_via_kleene`)**:
   Any nontrivial semantic property `P` cannot be decided by a total computable `D`,
   proved in 4 lines by applying `kleene_recursion_theorem` to `f c := if D c then c₀ else c₁`!
-/

namespace ComplexityTheory.KleeneRecursion

/-! ## Section 1: Kleene's Self-Referential Computability Model -/

structure KleeneModel where
  Code : Type
  Input : Type
  Output : Type
  eval : Code → Input → Option Output
  evalCode : Code → Code → Option Code
  /-- Kleene's diagonalizer `d`: `d w` evaluates `w` on `w`; if that produces code `q`,
      it runs `q` on `x` (and diverges if `w(w)` diverges). -/
  d : Code → Code
  d_spec : ∀ w x, eval (d w) x =
    match evalCode w w with
    | some q => eval q x
    | none => none

/-- Two programs are semantically equivalent iff they compute the same partial function. -/
def SemEq (M : KleeneModel) (c₁ c₂ : M.Code) : Prop :=
  ∀ x, M.eval c₁ x = M.eval c₂ x

/-- A transformation `f : Code → Code` is `d`-computable (realized via s-m-n composition
    with `d`) if there exists a program `p` computing `w ↦ f (d w)`. -/
def HasDComposer (M : KleeneModel) (f : M.Code → M.Code) : Prop :=
  ∃ p : M.Code, ∀ w : M.Code, M.evalCode p w = some (f (M.d w))

/-! ## Section 2: Kleene's Recursion Theorem -/

/-- **Kleene's Second Recursion Theorem (`kleene_recursion_theorem`)**:
    For every computable code transformation `f : M.Code → M.Code` (with composer `p`),
    there exists a program `e : M.Code` (explicitly `e = M.d p`) that is semantically
    equivalent to `f e`:
    `∀ x, M.eval e x = M.eval (f e) x`! -/
theorem kleene_recursion_theorem (M : KleeneModel) (f : M.Code → M.Code)
    (hf : HasDComposer M f) :
    ∃ e : M.Code, SemEq M e (f e) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨M.d p, fun x => ?_⟩
  rw [M.d_spec p x, hp p]

/-! ## Section 3: Quines & Rice's Theorem via Fixed Points -/

/-- **Quine Existence (`quine_exists`)**:
    If every code `c` can be wrapped into a constant program `constProg c` that outputs
    `toOut c` on all inputs, and `constProg` has a `d`-composer, then there exists a
    self-printing **quine** `q` with `∀ x, M.eval q x = some (toOut q)`! -/
theorem quine_exists (M : KleeneModel) (toOut : M.Code → M.Output)
    (constProg : M.Code → M.Code)
    (hconst : ∀ c x, M.eval (constProg c) x = some (toOut c))
    (hcomp : HasDComposer M constProg) :
    ∃ q : M.Code, ∀ x, M.eval q x = some (toOut q) := by
  obtain ⟨q, hq⟩ := kleene_recursion_theorem M constProg hcomp
  refine ⟨q, fun x => ?_⟩
  rw [hq x, hconst q x]

/-- **Rice's Theorem via Kleene's Recursion Theorem (`rice_via_kleene`)**:
    For any semantic property `P` with witnesses `P c₁` and `¬ P c₀`, no Boolean
    decider `D` whose flip `fun c => if D c then c₀ else c₁` is `d`-computable can
    decide `P`! -/
theorem rice_via_kleene (M : KleeneModel) (P : M.Code → Prop)
    (hsem : ∀ c₁ c₂, SemEq M c₁ c₂ → (P c₁ ↔ P c₂))
    (c₁ c₀ : M.Code) (hc₁ : P c₁) (hc₀ : ¬ P c₀)
    (D : M.Code → Bool)
    (hcomp : HasDComposer M (fun c => if D c then c₀ else c₁)) :
    ¬ (∀ c, D c = true ↔ P c) := by
  intro hD
  obtain ⟨e, he⟩ := kleene_recursion_theorem M (fun c => if D c then c₀ else c₁) hcomp
  have hiff : P e ↔ P (if D e then c₀ else c₁) := hsem e _ he
  cases hDe : D e
  · have hP1 : P (if D e then c₀ else c₁) := by simp [hDe]; exact hc₁
    have hPe : P e := hiff.mpr hP1
    have hDt : D e = true := (hD e).mpr hPe
    rw [hDe] at hDt; cases hDt
  · have hPe : P e := (hD e).mp hDe
    have hP0 : P (if D e then c₀ else c₁) := hiff.mp hPe
    simp [hDe] at hP0
    exact hc₀ hP0

end ComplexityTheory.KleeneRecursion

#print axioms ComplexityTheory.KleeneRecursion.kleene_recursion_theorem
#print axioms ComplexityTheory.KleeneRecursion.quine_exists
#print axioms ComplexityTheory.KleeneRecursion.rice_via_kleene
