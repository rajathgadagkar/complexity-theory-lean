# Proof Audit: 97 — Karp's $\mathrm{3SAT} \le_p \mathrm{3COL}$ and $\mathrm{3SAT} \le_p \mathrm{HAMCYCLE}$ Reductions

## Verification Summary

- **File**: `theorems/97-karp-3sat-3col-hamcycle/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.Karp3Sat3ColHamCycle.threeSat_iff_threeCol' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.Karp3Sat3ColHamCycle.threeSat_hamCycle_tour_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact bidirectional $\mathrm{3SAT} \leftrightarrow \mathrm{3COL}$ equivalence and $\mathrm{HAMCYCLE}$ tour completeness |
