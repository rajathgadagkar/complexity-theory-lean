# Proof Audit: 90 — Tseitin Resolution Width Lower Bound

## Verification Summary

- **File**: `theorems/90-tseitin-resolution-width/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.TseitinResolutionWidth.xor_fold_vertexParity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.TseitinResolutionWidth.tseitin_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.TseitinResolutionWidth.tseitin_proper_subset_sat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.TseitinResolutionWidth.tseitin_width_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Mod-2 handshaking unsatisfiability, path-flipping proper-subset satisfiability, and BSW tree-splitting width bound |
