# Audit Report: Yao's Minimax Principle & Distributional Query Complexity

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/37-yao-minimax-principle/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.YaoMinimax.yao_minimax_easy' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.YaoMinimax.saddle_point_minimax' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.YaoMinimax.or_det_onehot_sum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.YaoMinimax.or_rand_query_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: Double-expectation swapping, weighted averaging, Yao's Minimax Principle, saddle-point equilibrium equality, deterministic one-hot query complexity for $\mathrm{OR}_n$, and the $(n + 1) / 2$ randomized query lower bound are all proved from first principles.
- **Exact standard Lean axioms only**: All exported theorems depend solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
