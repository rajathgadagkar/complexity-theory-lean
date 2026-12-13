# Audit Report — Theorem 133: Approximation Algorithms & Gap-Preserving Reductions

- **Theorem Directory**: `theorems/133-approximation-gap-reductions`
- **Lean Version**: `leanprover/lean4:v4.36.0`
- **Dependencies**: None (pure Lean 4 core, zero Mathlib)
- **Exit Code**: `0` (zero warnings, zero errors)

## Axiom Verification (`#print axioms`)

```text
'ComplexityTheory.ApproximationAndGaps.vertex_cover_two_approx' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ApproximationAndGaps.max_cut_half_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ApproximationAndGaps.gap_reduction_decides_promise' depends on axioms: [propext, Quot.sound]
```

## Soundness Checks

- Zero `sorry` / `sorryAx`
- Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`
- Zero custom axioms
- Both `vertex_cover_two_approx` and `gap_reduction_decides_promise` are constructive (`[propext, Quot.sound]`).
