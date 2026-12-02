# Audit Report: The Sum-Check Protocol & Shamir's Theorem (IP = PSPACE)

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/35-sum-check-protocol-ip-pspace/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.SumCheckIPPSPACE.upoly_root_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.SumCheckIPPSPACE.sumcheck_completeness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.SumCheckIPPSPACE.sumcheck_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.SumCheckIPPSPACE.shamir_linearization' depends on axioms: [propext]
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: Constructive Ruffini division, univariate root bound over arbitrary finite fields, $n$-round Sum-Check completeness and $nd/|F|$ soundness, and Shamir's linearization identity are all proved from first principles.
- **Exact standard Lean axioms only**: All exported theorems depend solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
