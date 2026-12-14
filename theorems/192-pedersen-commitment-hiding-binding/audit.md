# Verification Audit — Theorem 192: Pedersen Commitment Scheme (Perfect Hiding & Discrete-Log Binding)

- **File**: `theorems/192-pedersen-commitment-hiding-binding/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.PedersenCommitment.pedersen_unique_randomness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.PedersenCommitment.pedersen_perfect_hiding' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.PedersenCommitment.pedersen_binding_extracts_dlog' depends on axioms: [propext, Quot.sound]
```
