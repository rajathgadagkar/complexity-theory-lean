# Gödel's First Incompleteness Theorem (Gödel 1931 & Rosser 1936)

## Historical Context

In 1931, **Kurt Gödel** proved that no consistent, recursively axiomatized formal system capable of expressing elementary arithmetic can be complete: there always exist arithmetical truths unprovable in the system. In 1936, **J. Barkley Rosser** eliminated Gödel's $\omega$-consistency assumption by constructing a witness-comparison sentence requiring only simple consistency.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.GodelsFirstIncompleteness`), we formalize `FormalSystem`, `RepresentsUnprov`, and `RosserSystem`, and prove:

1. **Diagonal Fixed-Point Lemma (`diagonal_fixed_point`)**:
   For every unary formula `F`, there exists a sentence `G` satisfying `S.TrueInN G ↔ S.TrueInN (S.subst F (S.code G))` and `S.Provable G ↔ S.Provable (S.subst F (S.code G))`.

2. **Gödel's First Incompleteness Theorem (`godel_first_incompleteness`)**:
   For `G := S.diag R.unprovForm`:
   - If `S` is sound, `G` is true in $\mathbb{N}$ yet unprovable (`S.TrueInN G ∧ ¬ S.Provable G`).
   - If `S` is consistent and $\omega$-consistent at `unprovForm`, `G` is independent (`¬ S.Provable G ∧ ¬ S.Provable (S.neg G)`).

3. **Gödel–Rosser Incompleteness Theorem (`godel_rosser_incompleteness`)**:
   Assuming **only** simple consistency of `S`, Rosser's sentence `R := S.diag RS.rosserForm` satisfies `¬ S.Provable R ∧ ¬ S.Provable (S.neg R)`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/83-godels-first-incompleteness/Theorem.lean` (exit code 0, zero warnings).
