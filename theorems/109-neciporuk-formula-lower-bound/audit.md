# Proof Audit: 109 — Nečiporuk's Formula Size Lower Bound

## Verification Summary

- **File**: `theorems/109-neciporuk-formula-lower-bound/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.NeciporukFormulaBound.baseCover_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.NeciporukFormulaBound.baseCover_length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.NeciporukFormulaBound.neciporuk_subfunction_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.NeciporukFormulaBound.neciporuk_block_sum_le_leafSize' depends on axioms: [propext, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact $4 \cdot 16^{k-1} = 4^{2k-1}$ subfunction bound over $B_2$ and disjoint-block leaf summation |
