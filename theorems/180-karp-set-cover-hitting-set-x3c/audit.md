# Verification Audit — Theorem 180: Karp's Set Cover, Hitting Set Duality & Exact Cover Reductions

- **File**: `theorems/180-karp-set-cover-hitting-set-x3c/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.KarpSetCover.setCover_iff_hittingSet_dual' does not depend on any axioms
'ComplexityTheory.KarpSetCover.vertexCover_iff_setCover' depends on axioms: [propext]
'ComplexityTheory.KarpSetCover.x3c_iff_setCover_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```
