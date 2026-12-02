# Verification Audit — Theorem 9: Ladner's Theorem

- **File:** `theorems/09-ladners-theorem/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.Ladner.step_fn_unbounded_or_eventually_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.Ladner.step_fn_crosses' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.Ladner.no_even_sticking_point' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.Ladner.no_odd_sticking_point' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.Ladner.f_tends_to_infty' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.Ladner.ladners_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.Ladner.np_ne_p_union_npc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Step-function dichotomy, intermediate value, Lemmas 5.1 & 5.2, and main theorem proved from first principles. |
| Faithful definitions | Pass | Exact delayed-diagonalization structure of Ladner (1975) and Arora–Barak §2.7. |
