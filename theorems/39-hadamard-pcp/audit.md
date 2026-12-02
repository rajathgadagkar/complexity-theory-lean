# Audit Report: The Exponential-Length Hadamard PCP

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/39-hadamard-pcp/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.HadamardPCP.self_correct_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.HadamardPCP.outer_product_completeness' depends on axioms: [propext]
'ComplexityTheory.HadamardPCP.outer_product_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.HadamardPCP.quad_system_completeness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.HadamardPCP.quad_system_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: XOR-translation invariance, local self-correction union bound, Freivalds $1/4$ outer-product rejection bound over $\mathbb{F}_2$, and exact $1/2$ random linear combination soundness are all proved from first principles.
- **Exact standard Lean axioms only**: All exported theorems depend solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
