# Verification Audit — Theorem 8: Space Hierarchy Theorem & $\mathbf{L} \subsetneq \mathbf{PSPACE}$

- **File:** `theorems/08-space-hierarchy-theorem/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.SpaceHierarchy.log2_succ_littleO_id' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.SpaceHierarchy.pow_littleO_pow' depends on axioms: [propext]
'ComplexityTheory.SpaceHierarchy.space_hierarchy' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.SpaceHierarchy.dspace_poly_hierarchy' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.SpaceHierarchy.l_strict_subset_pspace' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero `Classical.choice` | Pass | Entirely constructive (only `propext` and `Quot.sound`). |
| Faithful definitions | Pass | Captures constant-factor space simulation overhead (`f(n) = o(g(n))` with no log factor) and explicit separation `L ⊊ PSPACE`. |
