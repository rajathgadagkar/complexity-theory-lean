# Audit Report: The Polynomial Method in Query Complexity

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/42-polynomial-method-query-complexity/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.PolynomialMethodQuery.polyMul_deg_le' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.PolynomialMethodQuery.dtree_to_poly_deg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PolynomialMethodQuery.or_deg_eq_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PolynomialMethodQuery.or_det_query_ge_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PolynomialMethodQuery.quantum_query_deg_le_2T' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: Multilinear product degree subadditivity, deterministic decision-tree polynomialization ($\deg(f) \le D(f)$), exact alternating-sum proof of $\deg(\mathrm{OR}_n) = n$ and $D(\mathrm{OR}_n) \ge n$, and the BBCMW $\le 2T$ quantum query acceptance-probability degree theorem are all proved from first principles.
- **Exact standard Lean axioms only**: All exported theorems depend solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
