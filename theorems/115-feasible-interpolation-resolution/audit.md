# Proof Audit: 115 — Krajíček–Pudlák–Sgall Feasible Interpolation for Resolution

## Verification Summary

- **File**: `theorems/115-feasible-interpolation-resolution/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.FeasibleInterpolation.extractInterp_size' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.FeasibleInterpolation.interp_invariant' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.FeasibleInterpolation.feasible_interpolation_resolution' depends on axioms: [propext, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only `[propext, Quot.sound]` used |
| Mathematical fidelity | PASS | Constructive linear-size interpolant extraction and inductive soundness for Resolution |
