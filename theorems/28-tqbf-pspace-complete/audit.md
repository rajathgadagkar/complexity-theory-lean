# Kernel Axiom Audit — Theorem 28: $\mathrm{TQBF}$ is $\mathbf{PSPACE}$-Complete

## Verification Command

```bash
lean theorems/28-tqbf-pspace-complete/Theorem.lean
```

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (zero Mathlib)
- **Exit Status:** `0` (zero errors, zero warnings)

## `#print axioms` Output

```text
'ComplexityTheory.TQBFPSpace.evalSpace_le_size' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TQBFPSpace.reachQBF_size_linear' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TQBFPSpace.reachQBF_sound_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.TQBFPSpace.tqbf_pspace_hard' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

- [x] Zero `sorry` / `sorryAx`
- [x] Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`
- [x] Zero custom `axiom` declarations
- [x] `evalSpace_le_size` and `reachQBF_size_linear` are completely constructive (zero `Classical.choice`)
