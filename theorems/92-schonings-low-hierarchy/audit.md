# Proof Audit: 92 — Schöning's Low Hierarchy Theorem

## Verification Summary

- **File**: `theorems/92-schonings-low-hierarchy/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.SchoningLowHierarchy.np_inter_conp_in_low1' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.SchoningLowHierarchy.low_hierarchy_monotone' depends on axioms: [propext]
'ComplexityTheory.SchoningLowHierarchy.low_npc_collapses_ph' depends on axioms: [propext]
'ComplexityTheory.SchoningLowHierarchy.np_ppoly_in_low3' does not depend on any axioms
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used (`np_ppoly_in_low3` uses zero axioms) |
| Mathematical fidelity | PASS | Low hierarchy inclusion, monotonicity, PH collapse, and $\mathrm{Low}_3$ bound |
