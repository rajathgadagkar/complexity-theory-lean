# Proof Audit: 110 — Andreev's Formula Shrinkage & Universal Function Framework

## Verification Summary

- **File**: `theorems/110-andreev-formula-shrinkage/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.AndreevFormulaShrinkage.restrict_sound' depends on axioms: [propext]
'ComplexityTheory.AndreevFormulaShrinkage.restrict_leafSize_le_live' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AndreevFormulaShrinkage.subbotovskaya_annihilation_and' depends on axioms: [propext]
'ComplexityTheory.AndreevFormulaShrinkage.subbotovskaya_annihilation_or' depends on axioms: [propext]
'ComplexityTheory.AndreevFormulaShrinkage.andreev_restriction_recovers_f' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | De Morgan constant-folding shrinkage, Subbotovskaya sibling annihilation, and Andreev block-parity restriction recovery |
