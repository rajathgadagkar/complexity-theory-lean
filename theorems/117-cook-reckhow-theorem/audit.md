# Proof Audit: 117 — The Cook–Reckhow Theorem (1979)

## Verification Summary

- **File**: `theorems/117-cook-reckhow-theorem/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.CookReckhow.polyBound_comp_ge' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.CookReckhow.cook_reckhow_taut_iff' depends on axioms: [propext]
'ComplexityTheory.CookReckhow.cook_reckhow_np_eq_conp' depends on axioms: [propext, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only `[propext]` / `[propext, Quot.sound]` used |
| Mathematical fidelity | PASS | Exact Cook–Reckhow equivalence between polynomially bounded proof systems, $\mathrm{TAUT} \in \mathbf{NP}$, and $\mathbf{coNP} \subseteq \mathbf{NP}$ |
