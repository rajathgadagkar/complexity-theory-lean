# Verification Audit — Theorem 24: Mahaney's Theorem

- **File:** `theorems/24-mahaneys-theorem/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.MahaneysTheorem.exists_max_witness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.MahaneysTheorem.pruneOne_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.MahaneysTheorem.mahaney_search_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.MahaneysTheorem.mahaneys_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Complete executable interval-pruning algorithm (`mahaneySearch`) with zero oracle queries to $S$. |
| Faithful definitions | Pass | Exact Arora–Barak / Ogiwara–Watanabe interval-pruning proof of Mahaney's Theorem (1982). |
