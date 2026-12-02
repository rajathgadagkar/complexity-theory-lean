# Proof Audit: 81 — The Alon–Matias–Szegedy (AMS) F2 Streaming Sketch

## Verification Summary

- **File**: `theorems/81-ams-f2-streaming-sketch/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.AMSStreaming.four_tuple_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.AMSStreaming.ams_unbiased_expectation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.AMSStreaming.ams_fourth_moment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.AMSStreaming.ams_variance_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.AMSStreaming.ams_chebyshev_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact 4-wise independent moment cancellation, $E[Z^2] = F_2$, $E[Z^4] \le 3 F_2^2$, $\mathrm{Var}[Z^2] \le 2 F_2^2$, and cleared-denominator Chebyshev bound |
