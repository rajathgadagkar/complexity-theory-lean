# Audit Report — Theorem 131: Johnson–Papadimitriou–Yannakakis PLS & Local Search Complexity

- **Theorem Directory**: `theorems/131-pls-local-search-complexity`
- **Lean Version**: `leanprover/lean4:v4.36.0`
- **Dependencies**: None (pure Lean 4 core, zero Mathlib)
- **Exit Code**: `0` (zero warnings, zero errors)

## Axiom Verification (`#print axioms`)

```text
'ComplexityTheory.PLSLocalSearch.pls_local_optimum_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PLSLocalSearch.pls_reduction_sound' does not depend on any axioms
'ComplexityTheory.PLSLocalSearch.local_max_cut_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Soundness Checks

- Zero `sorry` / `sorryAx`
- Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`
- Zero custom axioms
- `pls_reduction_sound` is completely axiom-free (`does not depend on any axioms`).
