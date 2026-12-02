# Audit Report: The Nisan–Wigderson PRG & Hardness vs. Randomness

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/40-nisan-wigderson-prg/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.NisanWigdersonPRG.yaoPred_pointwise' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.NisanWigdersonPRG.yao_distinguisher_to_predictor' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.NisanWigdersonPRG.nw_overlap_dependence' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.NisanWigdersonPRG.nw_averaging_hard_function' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: Yao's pointwise next-bit predictor identity, hybrid distinguisher-to-predictor averaging, Nisan–Wigderson combinatorial design overlap projection, and outside-seed-fixing averaging are all proved from first principles.
- **Exact standard Lean axioms only**: All exported theorems depend solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
