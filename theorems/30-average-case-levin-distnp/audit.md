# Kernel Axiom Audit — Theorem 30: Average-Case Complexity (Levin's AvgP, DistNP & Domination)

## Verification Command

```bash
lean theorems/30-average-case-levin-distnp/Theorem.lean
```

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (zero Mathlib)
- **Exit Status:** `0` (zero errors, zero warnings)

## `#print axioms` Output

```text
'ComplexityTheory.AverageCaseLevin.naive_exp_not_closed_under_squaring' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AverageCaseLevin.levin_closed_under_power' depends on axioms: [propext]
'ComplexityTheory.AverageCaseLevin.levin_closed_under_add' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AverageCaseLevin.levin_closed_under_mul' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AverageCaseLevin.dominated_expectation_transfer' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AverageCaseLevin.avgReduction_preserves_levinAvgPoly' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AverageCaseLevin.domination_trans' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AverageCaseLevin.avgReduction_trans' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

- [x] Zero `sorry` / `sorryAx`
- [x] Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`
- [x] Zero custom `axiom` declarations
- [x] **100% Constructive**: zero `Classical.choice` across all 8 exported theorems
