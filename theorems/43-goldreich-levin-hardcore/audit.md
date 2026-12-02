# Proof Audit: 43 — Goldreich–Levin Hardcore Predicate Theorem

## Verification Summary

- **File**: `theorems/43-goldreich-levin-hardcore/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.GoldreichLevin.parseval_hadamard' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.GoldreichLevin.goldreich_levin_list_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.GoldreichLevin.prefixMass_split' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.GoldreichLevin.gl_level_width_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.GoldreichLevin.predictor_bias_implies_heavy' depends on axioms: [propext, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact integer Parseval, $|L_\varepsilon| \le 1/\varepsilon^2$, prefix-tree width bound, and predictor bias inversion |
| No vacuously true hypotheses | PASS | Quantifies over all $n : \mathbb{N}$, predictors $P : \mathrm{List\ Bool} \to \mathrm{Bool}$, and thresholds $\mathrm{num}, \mathrm{den}$ |
