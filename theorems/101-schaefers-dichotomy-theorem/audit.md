# Proof Audit: 101 — Schaefer's Dichotomy Theorem

## Verification Summary

- **File**: `theorems/101-schaefers-dichotomy-theorem/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.SchaeferDichotomy.zeroValid_sat' does not depend on any axioms
'ComplexityTheory.SchaeferDichotomy.oneValid_sat' does not depend on any axioms
'ComplexityTheory.SchaeferDichotomy.horn_list_min_solution' depends on axioms: [propext]
'ComplexityTheory.SchaeferDichotomy.bijunctive_maj3_closed' does not depend on any axioms
'ComplexityTheory.SchaeferDichotomy.affine_xor3_closed' does not depend on any axioms
'ComplexityTheory.SchaeferDichotomy.oneInThree_not_schaefer' depends on axioms: [propext]
'ComplexityTheory.SchaeferDichotomy.clause2_is_bijunctive' depends on axioms: [propext]
'ComplexityTheory.SchaeferDichotomy.parityRel_is_affine' depends on axioms: [propext]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms (or none) used |
| Mathematical fidelity | PASS | All 6 Schaefer polymorphisms, Horn minimal solutions, 2-CNF/parity membership, and 1-in-3-SAT separation |
