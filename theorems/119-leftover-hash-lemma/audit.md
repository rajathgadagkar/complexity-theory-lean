# Proof Audit: 119 — The Leftover Hash Lemma (Impagliazzo–Levin–Luby 1989)

## Verification Summary

- **File**: `theorems/119-leftover-hash-lemma/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.LeftoverHashLemma.sum_bucketWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.LeftoverHashLemma.sum_bucketWeight_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.LeftoverHashLemma.lhl_collision_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.LeftoverHashLemma.lhl_l2_uniformity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact 2-universal collision bound and cleared-denominator $L_2$ Leftover Hash Lemma |
