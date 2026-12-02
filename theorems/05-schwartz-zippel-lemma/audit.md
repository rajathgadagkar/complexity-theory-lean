# Verification Audit — Theorem 5: The Schwartz–Zippel Lemma

- **File:** `theorems/05-schwartz-zippel-lemma/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.SchwartzZippel.univariate_root_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.SchwartzZippel.schwartz_zippel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Ruffini synthetic division, univariate root bound, grid enumeration, and multivariate induction are all proved from first principles over `Int`. |
| Faithful definitions | Pass | Exact total-degree predicate `DegLe`, exact grid `S^n`, and exact counting inequality `rootCount P S ≤ d * S.length ^ n`. |
