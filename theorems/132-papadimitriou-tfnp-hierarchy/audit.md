# Audit Report — Theorem 132: Papadimitriou's TFNP Hierarchy

- **Theorem Directory**: `theorems/132-papadimitriou-tfnp-hierarchy`
- **Lean Version**: `leanprover/lean4:v4.36.0`
- **Dependencies**: None (pure Lean 4 core, zero Mathlib)
- **Exit Code**: `0` (zero warnings, zero errors)

## Axiom Verification (`#print axioms`)

```text
'ComplexityTheory.TFNPHierarchy.undirected_handshaking_even' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TFNPHierarchy.ppa_odd_degree_partner' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.TFNPHierarchy.ppad_subset_ppa' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TFNPHierarchy.ppp_pigeonhole_total' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Soundness Checks

- Zero `sorry` / `sorryAx`
- Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`
- Zero custom axioms
- `undirected_handshaking_even` and `ppad_subset_ppa` are constructive (`[propext, Quot.sound]`).
