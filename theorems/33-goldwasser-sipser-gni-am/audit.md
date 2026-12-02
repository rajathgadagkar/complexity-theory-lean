# Audit Report: Goldwasser–Sipser Set Lower-Bound Protocol & GNI ∈ AM

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/33-goldwasser-sipser-gni-am/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.GoldwasserSipserAM.gs_small_set_soundness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.GoldwasserSipserAM.gs_large_set_completeness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.GoldwasserSipserAM.gs_protocol_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.GoldwasserSipserAM.gni_orbit_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: Pairwise-independent hashing union bound, Bonferroni second-order inclusion–exclusion over duplicate-free finite lists, the exact $3/8$ vs. $1/4$ public-coin gap, and the GNI orbit-size dichotomy are all proved from first principles.
- **Exact standard Lean axioms only**: All exported theorems depend solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
