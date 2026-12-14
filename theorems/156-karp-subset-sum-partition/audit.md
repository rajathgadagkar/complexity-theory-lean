# Verification Audit — Theorem 156: Karp's 3-SAT → Subset-Sum → Partition Reductions

- **File**: `theorems/156-karp-subset-sum-partition/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.KarpSubsetSumPartition.subsetSum_iff_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.KarpSubsetSumPartition.sat3_iff_karp_subsetSum' depends on axioms: [propext, Classical.choice, Quot.sound]
```
