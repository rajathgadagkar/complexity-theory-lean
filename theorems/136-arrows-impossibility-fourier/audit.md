# Audit Report — Theorem 136: Arrow's Impossibility Theorem & Kalai's Fourier Characterization

- **Theorem Directory**: `theorems/136-arrows-impossibility-fourier`
- **Lean Version**: `leanprover/lean4:v4.36.0`
- **Dependencies**: None (pure Lean 4 core, zero Mathlib)
- **Exit Code**: `0` (zero warnings, zero errors)

## Axiom Verification (`#print axioms`)

```text
'ComplexityTheory.ArrowKalai.arrow_impossibility_dictator' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ArrowKalai.kalai_dictator_fourier_weight_one' depends on axioms: [propext, Quot.sound]
```

## Soundness Checks

- Zero `sorry` / `sorryAx`
- Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`
- Zero custom axioms
- `kalai_dictator_fourier_weight_one` is constructive (`[propext, Quot.sound]`).
