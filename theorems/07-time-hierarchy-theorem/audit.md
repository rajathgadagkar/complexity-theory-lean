# Verification Audit — Theorem 7: Deterministic Time Hierarchy Theorem & $\mathbf{P} \subsetneq \mathbf{EXP}$

- **File:** `theorems/07-time-hierarchy-theorem/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.TimeHierarchy.two_pow_ge_sq' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TimeHierarchy.pow_le_two_pow' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TimeHierarchy.poly_log_littleO' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TimeHierarchy.exp_log_littleO' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TimeHierarchy.time_hierarchy' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TimeHierarchy.dtime_poly_hierarchy' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TimeHierarchy.p_strict_subset_exp' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero `Classical.choice` | Pass | Entirely constructive (depends only on `propext` and `Quot.sound`). |
| Faithful definitions | Pass | All asymptotic bounds (`pow_le_two_pow`, `poly_log_littleO`, `exp_log_littleO`), padded descriptions, and `O(T log T)` clocked diagonalization are proved explicitly. |
