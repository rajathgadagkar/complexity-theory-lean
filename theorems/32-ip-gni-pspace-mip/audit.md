# Audit Report: Interactive Proofs (GNI ∈ IP, IP ⊆ PSPACE, MIP ⊆ NEXP)

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/32-ip-gni-pspace-mip/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.InteractiveProofs.gni_ip_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.InteractiveProofs.gni_ip_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.InteractiveProofs.evalWithProver_le_opt' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.InteractiveProofs.optAcceptCount_achieved' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.InteractiveProofs.ip_evalSpace_eq_depth' depends on axioms: [propext]
'ComplexityTheory.InteractiveProofs.mip_in_nexp_witness' depends on axioms: [propext, Quot.sound]
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: GNI completeness and soundness, alternating game-tree optimal prover equivalence, linear-in-depth PSPACE recursion bound, and two-prover MIP witness characterization are all proved from first principles.
- **Exact standard Lean axioms only**: All exported theorems depend solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
