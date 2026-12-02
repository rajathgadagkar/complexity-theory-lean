# Verification Audit — Theorem 6: Deterministic Communication Complexity & Fooling Sets

- **File:** `theorems/06-communication-complexity-fooling-sets/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.CommunicationComplexity.Protocol.leaves_le_two_pow_depth' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.CommunicationComplexity.Protocol.transcript_rectangle' depends on axioms: [propext]
'ComplexityTheory.CommunicationComplexity.Protocol.transcript_monochromatic' depends on axioms: [propext]
'ComplexityTheory.CommunicationComplexity.fooling_set_leaves_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.CommunicationComplexity.fooling_set_depth_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.CommunicationComplexity.eq_comm_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Inductive protocol trees, transcript rectangles, fooling-set injectivity, and `EQ_n` lower bound are all proved from first principles. |
| Faithful definitions | Pass | Exact Yao (1979) deterministic two-party communication tree model. |
