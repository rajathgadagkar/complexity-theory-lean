# Audit Report — Theorem 140: Reed–Solomon Codes, Singleton Bound & Unique Decoding

- **Theorem Directory**: `theorems/140-reed-solomon-singleton-decoding`
- **Lean Version**: `leanprover/lean4:v4.36.0`
- **Dependencies**: None (pure Lean 4 core, zero Mathlib)
- **Exit Code**: `0` (zero warnings, zero errors)

## Axiom Verification (`#print axioms`)

```text
'ComplexityTheory.ReedSolomonSingleton.hammingDist_triangle' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ReedSolomonSingleton.unique_decoding_radius' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ReedSolomonSingleton.singleton_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ReedSolomonSingleton.reed_solomon_mds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Soundness Checks

- Zero `sorry` / `sorryAx`
- Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`
- Zero custom axioms
- `hammingDist_triangle` and `unique_decoding_radius` are constructive (`[propext, Quot.sound]`).
