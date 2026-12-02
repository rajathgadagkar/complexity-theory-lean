# Kernel Axiom Audit — Theorem 29: $\mathrm{CVP}$ is $\mathbf{P}$-Complete & the Class $\mathbf{NC}$

## Verification Command

```bash
lean theorems/29-cvp-p-complete-and-nc/Theorem.lean
```

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (zero Mathlib)
- **Exit Status:** `0` (zero errors, zero warnings)

## `#print axioms` Output

```text
'ComplexityTheory.CVPAndNC.tableauCircuit_size_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.CVPAndNC.cvp_p_hard' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.CVPAndNC.borodin_depth_to_space' depends on axioms: [propext]
'ComplexityTheory.CVPAndNC.balancedOr_depth' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.CVPAndNC.balancedOr_correct' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.CVPAndNC.balancedParity_depth' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.CVPAndNC.balancedParity_correct' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

- [x] Zero `sorry` / `sorryAx`
- [x] Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`
- [x] Zero custom `axiom` declarations
- [x] `borodin_depth_to_space` uses only `[propext]`; all $\mathbf{NC}^1$ circuit proofs use zero `Classical.choice`
