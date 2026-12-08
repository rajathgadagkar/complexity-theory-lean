# Proof Audit: 108 — Nisan–Szegedy & Query Complexity: Sensitivity, Block Sensitivity & Certificates

## Verification Summary

- **File**: `theorems/108-nisan-szegedy-degree-block-sensitivity/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.NisanSzegedyBounds.sensitivity_le_blockSensitivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.NisanSzegedyBounds.blockSensitivity_le_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.NisanSzegedyBounds.certificate_le_decisionTree' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.NisanSzegedyBounds.cert_one_zero_conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | $s(f) \le \mathrm{bs}(f) \le C(f) \le D(f)$ and 1/0-certificate conflict hitting-set theorem |
