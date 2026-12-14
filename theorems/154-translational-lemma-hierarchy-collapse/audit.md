# Verification Audit — Theorem 154: Translational Lemma & Hierarchy Collapse

- **File**: `theorems/154-translational-lemma-hierarchy-collapse/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.TranslationalLemma.unpadWord_padWord' depends on axioms: [propext]
'ComplexityTheory.TranslationalLemma.translational_lemma' does not depend on any axioms
'ComplexityTheory.TranslationalLemma.p_eq_np_implies_e_eq_ne' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TranslationalLemma.p_eq_np_implies_exp_eq_nexp' depends on axioms: [propext, Quot.sound]
```
