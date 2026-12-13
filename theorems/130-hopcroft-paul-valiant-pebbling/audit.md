# Proof Audit: 130 — Hopcroft–Paul–Valiant Pebbling Core (DTIME(t) ⊆ DSPACE(t / log t), 1977)

## Verification Summary

- **File**: `theorems/130-hopcroft-paul-valiant-pebbling/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.HopcroftPaulValiant.hpv_light_segment_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.HopcroftPaulValiant.hpv_external_edge_averaging' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.HopcroftPaulValiant.trivial_pebble_bound' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.HopcroftPaulValiant.hpv_space_time_tradeoff' depends on axioms: [propext, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact bounded-indegree DAG segment-averaging, black-pebbling play semantics, and HPV $O(t / \log t)$ tradeoff |
