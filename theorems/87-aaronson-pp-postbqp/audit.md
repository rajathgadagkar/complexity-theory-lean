# Proof Audit: 87 — Aaronson's Theorem ($\mathbf{PP} = \mathbf{PostBQP}$)

## Verification Summary

- **File**: `theorems/87-aaronson-pp-postbqp/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.AaronsonPostBQP.postbqp_in_pp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.AaronsonPostBQP.exists_dyadic_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.AaronsonPostBQP.pp_in_postbqp_amp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Sum-of-squares $\mathbf{PostBQP} \subseteq \mathbf{PP}$ gap and dyadic postselection amplification $\mathbf{PP} \subseteq \mathbf{PostBQP}$ |
