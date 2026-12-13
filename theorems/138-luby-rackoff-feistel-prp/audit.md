# Audit Report — Theorem 138: Luby–Rackoff Feistel Construction (PRP from PRF)

- **Theorem Directory**: `theorems/138-luby-rackoff-feistel-prp`
- **Lean Version**: `leanprover/lean4:v4.36.0`
- **Dependencies**: None (pure Lean 4 core, zero Mathlib)
- **Exit Code**: `0` (zero warnings, zero errors)

## Axiom Verification (`#print axioms`)

```text
'ComplexityTheory.LubyRackoffFeistel.feistelRound_left_inv' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.LubyRackoffFeistel.feistel3_bijective' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.LubyRackoffFeistel.luby_rackoff_collision_bound' depends on axioms: [propext, Quot.sound]
```

## Soundness Checks

- Zero `sorry` / `sorryAx`
- Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`
- Zero custom axioms
- All three main theorems are 100% constructive (`[propext, Quot.sound]`).
