# Verification Audit — Theorem 179: Fine-Grained 3-SUM Reductions (3-SUM ↔ 3-Array 3-SUM ↔ Target-Sum)

- **File**: `theorems/179-fine-grained-3sum-reductions/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.FineGrained3SUM.threeSum3_iff_targetSum' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.FineGrained3SUM.threeSum_to_threeSum3' does not depend on any axioms
'ComplexityTheory.FineGrained3SUM.threeSum3_iff_threeSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.FineGrained3SUM.conv3Sum_iff_packed_threeSum3' depends on axioms: [propext, Quot.sound]
```
