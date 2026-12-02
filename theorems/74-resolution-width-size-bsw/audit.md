# Proof Audit: 74 — Ben-Sasson–Wigderson Resolution Width–Size Tradeoff

## Verification Summary

- **File**: `theorems/74-resolution-width-size-bsw/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.BenSassonWigderson.ResProof.sound' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.BenSassonWigderson.restrictProof_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.BenSassonWigderson.liftProof_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.BenSassonWigderson.bsw_treelike_width_size' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Soundness of Resolution, restriction & lifting lemmas with `Clause.setWidth`, and full tree-like BSW theorem $P.\mathrm{size} < 2^d \implies \exists P',\; P'.\mathrm{width} \le F.\mathrm{maxWidth} + d$ |
