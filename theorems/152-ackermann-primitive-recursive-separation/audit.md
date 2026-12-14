# Verification Audit — Theorem 152: Ackermann Function & Primitive Recursive Separation

- **File**: `theorems/152-ackermann-primitive-recursive-separation/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.AckermannSeparation.ack_strict_mono_right' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AckermannSeparation.ack_mono_left' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AckermannSeparation.primRec_dominated' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AckermannSeparation.ack_diag_not_primRec' depends on axioms: [propext, Quot.sound]
```
