# Audit Report: The Razborov–Rudich Natural Proofs Barrier

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/38-razborov-rudich-natural-proofs/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.RazborovRudichNaturalProofs.natural_property_breaks_prf' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.RazborovRudichNaturalProofs.hybrid_triangle_inequality' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.RazborovRudichNaturalProofs.exists_hybrid_gap' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.RazborovRudichNaturalProofs.razborov_rudich_barrier' depends on axioms: [propext, Quot.sound]
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: Natural property largeness/usefulness, PRF distinguishing advantage, exact hybrid-walk triangle inequality and averaging, and the Razborov–Rudich barrier theorem are all proved from first principles.
- **100% constructive**: Zero `Classical.choice` across all exported theorems (`[propext, Quot.sound]` only).
