# Proof Audit: 67 — Rice's Theorem

## Verification Summary

- **File**: `theorems/67-rices-theorem/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.RicesTheorem.rices_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.RicesTheorem.emptiness_undecidable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.RicesTheorem.eq_program_undecidable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Full reduction from Halting via `gate` ($s$-$m$-$n$ composition), plus emptiness and program-equivalence corollaries |
