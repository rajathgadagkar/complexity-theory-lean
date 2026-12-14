# Verification Audit — Theorem 175: Gottesman–Knill Theorem (Clifford Simulation in Symplectic GF(2)^{2n})

- **File**: `theorems/175-gottesman-knill-clifford-simulation/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.GottesmanKnill.cliffordH_preserves_symp' depends on axioms: [propext]
'ComplexityTheory.GottesmanKnill.cliffordS_preserves_symp' depends on axioms: [propext]
'ComplexityTheory.GottesmanKnill.cliffordCNOT_preserves_symp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.GottesmanKnill.clifford_circuit_preserves_symp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.GottesmanKnill.clifford_circuit_linear' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.GottesmanKnill.clifford_circuit_invertible' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.GottesmanKnill.stabilizer_tableau_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```
