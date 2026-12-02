# Tarski's Undefinability of Truth

## Historical Context

In 1936, **Alfred Tarski** proved that no sufficiently expressive formal language capable of representing elementary arithmetic and diagonal self-substitution can define its own truth predicate, establishing the fundamental distinction between object language and metalanguage in mathematical logic.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.TarskianTruth`), we formalize `ArithLanguage` and `SatisfiesTSchema`, and prove:

1. **Carnap–Gödel–Tarski Diagonal Lemma (`diagonal_lemma`)**:
   For every unary formula `F`, there exists a sentence `γ` with `L.TrueInM γ ↔ L.TrueInM (L.subst F (L.code γ))`.

2. **Tarski's Undefinability of Truth (`tarski_undefinability_of_truth`)**:
   No unary formula `Tr` in `L` can satisfy `SatisfiesTSchema L Tr` (`∀ φ, L.TrueInM (L.subst Tr (L.code φ)) ↔ L.TrueInM φ`).

3. **Metalanguage Hierarchy (`tarski_no_self_truth_extension`)**:
   No external oracle representable inside `L` can serve as `L`'s own truth predicate.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/84-tarskis-undefinability-of-truth/Theorem.lean` (exit code 0, zero warnings).
