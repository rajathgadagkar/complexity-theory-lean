# Verification Audit — Theorem 174: Shor's Order-Finding-to-Factoring Reduction & QFT Interference Core

- **File**: `theorems/174-shor-order-finding-factoring-core/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.ShorOrderFindingCore.shor_nontrivial_factor' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ShorOrderFindingCore.shor_factor_15' does not depend on any axioms
'ComplexityTheory.ShorOrderFindingCore.CommRing.qft_constructive_interference' depends on axioms: [propext]
'ComplexityTheory.ShorOrderFindingCore.CommRing.qft_destructive_interference' depends on axioms: [propext]
```
