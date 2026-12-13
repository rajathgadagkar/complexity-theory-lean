# Verification Audit — Theorem 143: Misra–Gries Heavy Hitters & Count-Min Sketch

- **File**: `theorems/143-misra-gries-count-min-streaming/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.StreamingHeavyHitters.misra_gries_invariant' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.StreamingHeavyHitters.misra_gries_heavy_hitter_found' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.StreamingHeavyHitters.cm_never_underestimates' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.StreamingHeavyHitters.cm_universal_expected_error' depends on axioms: [propext, Quot.sound]
```
