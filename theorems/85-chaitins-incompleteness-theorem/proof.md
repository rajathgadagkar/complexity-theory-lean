# Chaitin's Incompleteness Theorem

## Historical Context

In 1971–1974, **Gregory J. Chaitin** established an information-theoretic counterpart to Gödel's First Incompleteness Theorem: every sound formal axiomatic system `S` has an explicit complexity ceiling $L_0 = |S| + O(1)$ beyond which `S` cannot prove that any string has Kolmogorov complexity $> L_0$, even though infinitely many strings are incompressible above $L_0$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.ChaitinIncompleteness`), we formalize `Decompressor`, `KAtLeast`, and `ChaitinSystem`, and prove:

1. **Infinitely Many Incompressible Numbers (`exists_incompressible_above`)**:
   For every threshold `L` and starting index `start`, there exists `x ≥ start` with `KAtLeast U x L`.

2. **Chaitin's Incompleteness Theorem (`chaitin_incompleteness_theorem`)**:
   For any sound formal system `S` and any threshold `L` with `S.berryLen L ≤ L`, `S` proves **zero** statements `S.ProvesK x L`, even though infinitely many `x` satisfy `KAtLeast U x L`.

3. **Explicit Linear-Plus-Log Ceiling (`chaitin_explicit_threshold`)**:
   For `L₀ := 2 * cS + 16`, `cS + 2 * (log2Floor L₀ + 1) ≤ L₀`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/85-chaitins-incompleteness-theorem/Theorem.lean` (exit code 0, zero warnings).
