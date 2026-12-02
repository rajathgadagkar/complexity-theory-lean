# Verification Audit — Theorem 20: Barrington's Theorem

- **File:** `theorems/20-barringtons-theorem/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.BarringtonsTheorem.is5Cycle_ne_id' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.BarringtonsTheorem.five_cycle_commutator' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.BarringtonsTheorem.barringtons_theorem' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | All $S_5$ identities checked via pure kernel `rfl` on `Fin 5`. |
| Zero custom `axiom` declarations | Pass | Entirely constructive proof with **zero `Classical.choice`**. |
| Faithful definitions | Pass | Width-5 permutation branching programs over $S_5$ simulating arbitrary fan-in-2 Boolean formulas in length $\le 4^d$. |
