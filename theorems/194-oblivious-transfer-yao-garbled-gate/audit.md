# Verification Audit — Theorem 194: 1-out-of-2 Oblivious Transfer & Yao's Garbled Gate Correctness Core

- **File**: `theorems/194-oblivious-transfer-yao-garbled-gate/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.OTYaoGarbledGate.ot_correctness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.OTYaoGarbledGate.ot_receiver_perfect_privacy' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.OTYaoGarbledGate.ot_sender_trapdoor_extraction' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.OTYaoGarbledGate.yao_garbled_gate_correct' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.OTYaoGarbledGate.yao_inactive_row_perfect_secrecy' depends on axioms: [propext, Quot.sound]
```
