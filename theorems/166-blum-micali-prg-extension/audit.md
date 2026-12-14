# Verification Audit — Theorem 166: Blum–Micali PRG Length Extension via Hybrid Argument

- **File**: `theorems/166-blum-micali-prg-extension/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.BlumMicaliPRG.hybrid_zero_eq_prg' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.BlumMicaliPRG.hybrid_m_eq_uniform' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.BlumMicaliPRG.hybrid_step_eq_onebit_dist' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.BlumMicaliPRG.blum_micali_prg_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
```
