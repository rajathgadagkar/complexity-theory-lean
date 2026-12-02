# Audit Report: PARITY Not in AC⁰ (Smolensky's Polynomial Method)

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/31-parity-not-in-ac0/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.ParityNotInAC0.monom_eq_parity_mul_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ParityNotInAC0.every_fn_is_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ParityNotInAC0.smolensky_degree_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ParityNotInAC0.smolensky_agreement_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ParityNotInAC0.parity_not_in_ac0' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: Every algebraic identity over $\mathbb{F}_3$, multilinear interpolation over $\{+1, -1\}^n$, degree reduction, finite surjection cardinality bound, and probabilistic averaging step is proved from scratch.
- **Exact standard Lean axioms only**: All exported theorems depend solely on Lean's standard foundational axioms `[propext, Classical.choice, Quot.sound]`.
