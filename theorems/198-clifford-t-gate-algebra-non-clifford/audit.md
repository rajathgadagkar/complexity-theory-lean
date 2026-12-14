# Verification Audit — Theorem 198: Clifford+T Gate Algebra over ℤ[√2, i] & Non-Cliffordness of the T Gate

- **File**: `theorems/198-clifford-t-gate-algebra-non-clifford/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.CliffordTAlgebra.zomega_fundamental_relations' does not depend on any axioms
'ComplexityTheory.CliffordTAlgebra.pauli_group_algebra' does not depend on any axioms
'ComplexityTheory.CliffordTAlgebra.clifford_conjugation_closure' does not depend on any axioms
'ComplexityTheory.CliffordTAlgebra.t_gate_relations' does not depend on any axioms
'ComplexityTheory.CliffordTAlgebra.t_gate_is_not_clifford' depends on axioms: [propext, Quot.sound]
```
