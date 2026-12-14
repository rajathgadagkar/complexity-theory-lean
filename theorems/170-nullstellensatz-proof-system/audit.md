# Verification Audit — Theorem 170: Nullstellensatz Proof System (Soundness & Parity Degree Lower Bound)

- **File**: `theorems/170-nullstellensatz-proof-system/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.NullstellensatzProofSystem.nullstellensatz_soundness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.NullstellensatzProofSystem.nullstellensatz_design_barrier' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.NullstellensatzProofSystem.parity_nullstellensatz_degree_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
