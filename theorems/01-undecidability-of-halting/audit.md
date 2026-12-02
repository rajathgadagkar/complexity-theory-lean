# Verification Audit — Theorem 1: Undecidability of the Halting Problem

- **File:** `theorems/01-undecidability-of-halting/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.Halting.cantor_no_surjection' depends on axioms: [propext]
'ComplexityTheory.Halting.decidable_iff_recognizable_and_co_recognizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.Halting.halting_undecidable' does not depend on any axioms
'ComplexityTheory.Halting.halt_compl_not_recognizable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Model assumptions are packaged inside `ComputabilityModel` structure parameters. |
| Faithful definitions | Pass | `HaltLang`, `Decides`, `Recognizes`, `pair_inj`, `diagonalize_spec`, `dovetail_spec` match the textbook definitions of Turing (1936) and Post (1944). |
| Constructive core | Pass | `halting_undecidable` depends on **zero axioms** (not even `Classical.choice` or `propext`). |
