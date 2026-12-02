# Proof Audit: 93 — Grädel's Theorem ($\mathbf{NL} = \mathbf{SO}\text{-Krom}$)

## Verification Summary

- **File**: `theorems/93-gradels-theorem-nl-so-krom/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.GradelsTheorem.so_krom_cycle_implies_unsat' depends on axioms: [propext]
'ComplexityTheory.GradelsTheorem.so_krom_reduces_to_2sat' does not depend on any axioms
'ComplexityTheory.GradelsTheorem.nl_nonreach_iff_so_krom' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | 2-SAT implication-graph reduction and exact non-reachability $\mathbf{SO}\exists$-Krom characterization |
