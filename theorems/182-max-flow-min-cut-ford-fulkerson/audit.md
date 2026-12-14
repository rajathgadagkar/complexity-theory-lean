# Verification Audit — Theorem 182: Max-Flow Min-Cut Theorem (Ford–Fulkerson Augmenting-Path Core)

- **File**: `theorems/182-max-flow-min-cut-ford-fulkerson/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.MaxFlowMinCut.flow_value_eq_cut_net_flow' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.MaxFlowMinCut.weak_max_flow_min_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.MaxFlowMinCut.ford_fulkerson_no_augmenting_path_implies_min_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
