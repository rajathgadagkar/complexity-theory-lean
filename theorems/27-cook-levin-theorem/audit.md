# Kernel Axiom Audit — Theorem 27: The Cook–Levin Theorem

## Verification Command

```bash
lean theorems/27-cook-levin-theorem/Theorem.lean
```

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (zero Mathlib)
- **Exit Status:** `0` (zero errors, zero warnings)

## `#print axioms` Output

```text
'ComplexityTheory.CookLevin.cnfTo3CNF_is3CNF' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.CookLevin.cnfTo3CNF_equisatisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.CookLevin.tableauToCNF_size_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.CookLevin.tableauToCNF_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.CookLevin.cook_levin_sat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.CookLevin.cook_levin_3sat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

- [x] Zero `sorry` / `sorryAx`
- [x] Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`
- [x] Zero custom `axiom` declarations
- [x] Concrete CNF, 3-CNF, clause-splitting reduction, and local-window tableau encoding verified end-to-end
