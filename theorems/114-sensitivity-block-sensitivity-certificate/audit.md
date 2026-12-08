# Proof Audit: 114 — Nisan's Certificate Complexity Bound ($C(f) \le \mathrm{bs}(f) \cdot s(f)$)

## Verification Summary

- **File**: `theorems/114-sensitivity-block-sensitivity-certificate/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.NisanCertBound.minimal_block_length_le_sensitivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.NisanCertBound.maximal_family_is_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.NisanCertBound.nisan_cert_le_bs_mul_s' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Complete proof of Nisan's $C(f, x) \le \mathrm{bs}(f, x) \cdot s(f)$ via minimal sensitive blocks |
