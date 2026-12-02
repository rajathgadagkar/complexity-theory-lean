# Audit Report: Zero-Knowledge Proofs for Graph Isomorphism and 3-Colouring

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/34-zero-knowledge-gi-3col/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.ZeroKnowledgeGI3Col.gi_zk_completeness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ZeroKnowledgeGI3Col.gi_zk_soundness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ZeroKnowledgeGI3Col.gi_perfect_zero_knowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.ZeroKnowledgeGI3Col.col3_zk_completeness' depends on axioms: [propext]
'ComplexityTheory.ZeroKnowledgeGI3Col.col3_zk_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ZeroKnowledgeGI3Col.col3_edge_view_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: Completeness, soundness, exact transcript-count bijection for Perfect Zero Knowledge of Graph Isomorphism, and completeness, $1/|E|$ soundness, and exact uniform $S_3$ edge-view distribution for 3-Colouring are all proved from first principles.
- **Exact standard Lean axioms only**: All exported theorems depend solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
