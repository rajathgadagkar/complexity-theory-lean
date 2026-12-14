# Verification Audit — Theorem 168: Schnorr Sigma Protocol (Completeness, Special Soundness & Perfect HVZK)

- **File**: `theorems/168-schnorr-sigma-protocol-hvzk/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.SchnorrSigmaProtocol.schnorr_completeness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.SchnorrSigmaProtocol.schnorr_special_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.SchnorrSigmaProtocol.schnorr_hvzk_accepts' does not depend on any axioms
'ComplexityTheory.SchnorrSigmaProtocol.schnorr_hvzk_perfect' depends on axioms: [propext, Quot.sound]
```
