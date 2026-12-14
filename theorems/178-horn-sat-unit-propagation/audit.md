# Verification Audit — Theorem 178: Horn-SAT Unit-Propagation Completeness & Minimal Model Characterization

- **File**: `theorems/178-horn-sat-unit-propagation/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.HornSAT.hornStep_monotone' depends on axioms: [propext]
'ComplexityTheory.HornSAT.hornSolve_le_any_model' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.HornSAT.hornSolve_all_definite' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.HornSAT.horn_sat_iff_minimal_model' depends on axioms: [propext, Quot.sound]
```
