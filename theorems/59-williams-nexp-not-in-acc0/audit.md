# Proof Audit: 59 — Ryan Williams's Theorem ($\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$)

## Verification Summary

- **File**: `theorems/59-williams-nexp-not-in-acc0/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.WilliamsACC0.succinct_witness_unsat_iff' depends on axioms: [propext]
'ComplexityTheory.WilliamsACC0.fastSAT_verifies_succinct_witness' depends on axioms: [propext]
'ComplexityTheory.WilliamsACC0.williams_algo_implies_lower_bound' does not depend on any axioms
'ComplexityTheory.WilliamsACC0.williams_nexp_not_in_acc0' does not depend on any axioms
'ComplexityTheory.WilliamsACC0.williams_savings_beat_overhead' depends on axioms: [propext]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only `[propext]` used; main lower-bound theorems use zero axioms |
| 100% Constructive | PASS | Zero `Classical.choice` across all 5 theorems |
| Mathematical fidelity | PASS | Exact succinct-witness-to-UNSAT reduction, speedup budget arithmetic, and algorithms-to-lower-bounds theorem |
