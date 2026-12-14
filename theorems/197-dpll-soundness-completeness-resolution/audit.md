# Verification Audit — Theorem 197: DPLL Soundness, Completeness & Equivalence to Tree-Like Resolution

- **File**: `theorems/197-dpll-soundness-completeness-resolution/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.DPLLResolution.resTree_sound' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.DPLLResolution.dpll_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.DPLLResolution.dpll_unsat_extracts_resolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.DPLLResolution.dpll_complete_iff_sat' depends on axioms: [propext, Classical.choice, Quot.sound]
```
