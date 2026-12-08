# Proof Audit: 120 — Yao's Next-Bit Test Theorem (1982)

## Verification Summary

- **File**: `theorems/120-yaos-next-bit-test/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.YaoNextBitTest.pointwise_nextBit_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.YaoNextBitTest.hybrid_telescope' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.YaoNextBitTest.nextBit_advantage_eq_hybrid_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.YaoNextBitTest.yao_next_bit_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact hybrid telescoping and next-bit predictor advantage equivalence |
