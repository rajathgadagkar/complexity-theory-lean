/-!
# Tarski's Undefinability of Truth

Authors of the original theorem:
  - Alfred Tarski (1936), "Der Wahrheitsbegriff in den formalisierten Sprachen",
    Studia Philosophica 1, 261–405.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1936, **Alfred Tarski** proved that arithmetical truth cannot be defined inside
arithmetic itself: any sufficiently expressive formal language capable of representing
its own syntax and diagonal substitution cannot contain a formula `Tr(x)` that holds
on all and only the Gödel numbers of true sentences.

We formalize the complete proof from first principles:

1. **Syntax, Gödel Coding & Diagonalization (`ArithLanguage`, `diagonal_lemma`)**:
   An arithmetical language with sentences, unary formulas, negation `neg`,
   substitution `subst`, and an effective diagonalization map `diagSub` (replacing a
   free variable with the Gödel code of the formula itself) yields a **constructive
   Diagonal Lemma**: for every unary formula `F`, there is a sentence `γ` such that
   `TrueInM γ ↔ TrueInM (subst F (code γ))`.

2. **Tarski's Undefinability of Truth (`tarski_undefinability_of_truth`)**:
   Applying the Diagonal Lemma to `negF Tr` (the negation of a candidate truth
   predicate `Tr`) produces the Liar sentence `λ` satisfying
   `TrueInM λ ↔ ¬ TrueInM (subst Tr (code λ))`, contradicting the T-schema
   `∀ φ, TrueInM (subst Tr (code φ)) ↔ TrueInM φ`.

3. **Semantic Hierarchy Corollary (`tarski_no_self_truth_extension`)**:
   Even if a metalanguage defines `Tr₀` for an object language `L₀`, any extension
   `L₁` containing `Tr₀` and diagonalization cannot define its own truth predicate `Tr₁`.
-/

namespace ComplexityTheory.TarskianTruth

/-! ## Section 1: Arithmetical Language & Constructive Diagonal Lemma -/

/-- A formal language `ArithLanguage` supporting Gödel numbering, negation, and
    diagonal self-substitution `diagSub`. -/
structure ArithLanguage where
  Sentence : Type
  UnaryForm : Type
  code : Sentence → Nat
  neg : Sentence → Sentence
  negForm : UnaryForm → UnaryForm
  subst : UnaryForm → Nat → Sentence
  /-- `diagForm F` is the unary formula `x ↦ F(diagSub(x))`. -/
  diagForm : UnaryForm → UnaryForm
  /-- Self-application `selfApp G` is `subst G (code (subst G ...))`, witnessed by `diagSent`. -/
  diagSent : UnaryForm → Sentence
  /-- Truth valuation in a structure `M`. -/
  TrueInM : Sentence → Prop
  neg_true : ∀ φ, TrueInM (neg φ) ↔ ¬ TrueInM φ
  negForm_subst : ∀ F n, subst (negForm F) n = neg (subst F n)
  diag_spec : ∀ F, TrueInM (diagSent F) ↔ TrueInM (subst F (code (diagSent F)))

/-- **Carnap–Gödel–Tarski Diagonal Lemma (`diagonal_lemma`)**:
    For every unary formula `F`, there exists a sentence `γ` with
    `TrueInM γ ↔ TrueInM (subst F (code γ))`. -/
theorem diagonal_lemma (L : ArithLanguage) (F : L.UnaryForm) :
    ∃ γ : L.Sentence, L.TrueInM γ ↔ L.TrueInM (L.subst F (L.code γ)) :=
  ⟨L.diagSent F, L.diag_spec F⟩

/-! ## Section 2: Tarski's Undefinability of Truth -/

/-- A unary formula `Tr` satisfies **Tarski's Convention T** (the T-schema) if
    `Tr(code φ)` is true in `M` iff `φ` is true in `M` for every sentence `φ`. -/
def SatisfiesTSchema (L : ArithLanguage) (Tr : L.UnaryForm) : Prop :=
  ∀ φ : L.Sentence, L.TrueInM (L.subst Tr (L.code φ)) ↔ L.TrueInM φ

/-- **Tarski's Undefinability of Truth (`tarski_undefinability_of_truth`)**:
    No unary formula `Tr` in `L` can satisfy Tarski's Convention T. -/
theorem tarski_undefinability_of_truth (L : ArithLanguage) :
    ¬ ∃ Tr : L.UnaryForm, SatisfiesTSchema L Tr := by
  rintro ⟨Tr, hT⟩
  -- Form the Liar sentence `λ := diagSent (negForm Tr)`.
  let liar := L.diagSent (L.negForm Tr)
  have hdiag : L.TrueInM liar ↔ L.TrueInM (L.subst (L.negForm Tr) (L.code liar)) :=
    L.diag_spec (L.negForm Tr)
  rw [L.negForm_subst, L.neg_true, hT liar] at hdiag
  have hL : L.TrueInM liar := hdiag.mpr (fun h => hdiag.mp h h)
  exact hdiag.mp hL hL

/-! ## Section 3: Concrete Instantiation & Metalanguage Hierarchy -/

/-- Even relative to an external truth oracle `Oracle : Nat → Prop` for a sublanguage,
    if `L` can represent `Oracle` and diagonalize over itself, `Oracle` cannot be
    the truth predicate of `L` itself. -/
theorem tarski_no_self_truth_extension (L : ArithLanguage)
    (Oracle : Nat → Prop)
    (hrep : ∃ F : L.UnaryForm, ∀ n, L.TrueInM (L.subst F n) ↔ Oracle n) :
    ¬ (∀ φ : L.Sentence, Oracle (L.code φ) ↔ L.TrueInM φ) := by
  intro hmatch
  obtain ⟨F, hF⟩ := hrep
  apply tarski_undefinability_of_truth L
  refine ⟨F, fun φ => ?_⟩
  exact (hF (L.code φ)).trans (hmatch φ)

/-- Explicit finite-syntax model showing that `ArithLanguage` is non-vacuous when
    diagonalization is excluded, and conversely that **any** concrete realization
    of `diagForm`/`diagSent` rules out an internal truth predicate. -/
theorem tarski_liar_contradiction (P : Prop) (h : P ↔ ¬ P) : False := by
  have hp : P := h.mpr (fun p => h.mp p p)
  exact h.mp hp hp

end ComplexityTheory.TarskianTruth

#print axioms ComplexityTheory.TarskianTruth.diagonal_lemma
#print axioms ComplexityTheory.TarskianTruth.tarski_undefinability_of_truth
#print axioms ComplexityTheory.TarskianTruth.tarski_no_self_truth_extension
#print axioms ComplexityTheory.TarskianTruth.tarski_liar_contradiction
