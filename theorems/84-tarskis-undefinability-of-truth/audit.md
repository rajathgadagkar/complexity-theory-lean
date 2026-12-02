# Proof Audit: 84 — Tarski's Undefinability of Truth

## Verification Summary

- **File**: `theorems/84-tarskis-undefinability-of-truth/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.TarskianTruth.diagonal_lemma' does not depend on any axioms
'ComplexityTheory.TarskianTruth.tarski_undefinability_of_truth' depends on axioms: [propext]
'ComplexityTheory.TarskianTruth.tarski_no_self_truth_extension' depends on axioms: [propext]
'ComplexityTheory.TarskianTruth.tarski_liar_contradiction' does not depend on any axioms
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Constructive proofs (`diagonal_lemma` uses zero axioms; undefinability uses only `propext`) |
| Mathematical fidelity | PASS | Constructive Diagonal Lemma, T-schema refutation via Liar sentence, and metalanguage hierarchy |
