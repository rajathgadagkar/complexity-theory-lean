# Verification Audit — Theorem 187: Algebraic Branching Programs (ABPs) & Valiant's Formula-to-ABP Simulation

- **File**: `theorems/187-algebraic-branching-programs-valiant/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.ValiantABP.evalABP_singleEdge' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ValiantABP.evalABP_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ValiantABP.evalABP_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ValiantABP.valiant_formula_to_abp_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ValiantABP.valiant_formula_to_abp_size' depends on axioms: [propext, Quot.sound]
```
