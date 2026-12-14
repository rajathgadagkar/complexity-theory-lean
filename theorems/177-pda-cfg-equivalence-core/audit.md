# Verification Audit — Theorem 177: Pushdown Automata (PDA) ↔ Context-Free Grammar Equivalence Core

- **File**: `theorems/177-pda-cfg-equivalence-core/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.PDACFGEquivalence.cfg_to_pda_sound' depends on axioms: [propext]
'ComplexityTheory.PDACFGEquivalence.cfg_to_pda_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PDACFGEquivalence.cfg_iff_pda_empty_stack' depends on axioms: [propext, Classical.choice, Quot.sound]
```
