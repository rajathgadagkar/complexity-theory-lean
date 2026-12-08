# Proof Audit: 118 — The Baur–Strassen Theorem (1983)

## Verification Summary

- **File**: `theorems/118-baur-strassen-theorem/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.BaurStrassen.backStep_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.BaurStrassen.baur_strassen_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.BaurStrassen.baur_strassen_size_bound' depends on axioms: [propext, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact dual-number reverse-mode adjoint backpropagation correctness and $5S$ size bound |
