# Proof Audit: 112 — One-Way Communication Lower Bound for $\mathrm{INDEX}_n$ & Streaming Space Bound

## Verification Summary

- **File**: `theorems/112-index-one-way-communication-streaming/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.IndexOneWayStreaming.index_one_way_injective' depends on axioms: [Quot.sound]
'ComplexityTheory.IndexOneWayStreaming.index_one_way_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.IndexOneWayStreaming.streaming_set_membership_space_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | $2^n \le M$ one-way $\mathrm{INDEX}_n$ lower bound and $2^n \le S$ streaming set-membership space bound |
