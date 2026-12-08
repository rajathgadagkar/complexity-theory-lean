# Proof Audit: 105 — Downey–Fellows Parameterized Complexity: $\mathbf{FPT} \iff$ Kernelization & Buss's $O(k^2)$ Kernel

## Verification Summary

- **File**: `theorems/105-downey-fellows-fpt-kernelization/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.DowneyFellowsFPT.fpt_implies_kernel' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.DowneyFellowsFPT.kernel_implies_fpt' does not depend on any axioms
'ComplexityTheory.DowneyFellowsFPT.buss_high_degree_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.DowneyFellowsFPT.buss_edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms (or none) used |
| Mathematical fidelity | PASS | Exact $\mathbf{FPT} \iff$ kernelization equivalence and Buss's $O(k^2)$ Vertex Cover kernel |
