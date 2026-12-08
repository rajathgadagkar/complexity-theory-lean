# Proof Audit: 113 — Aho–Ullman–Yannakakis Theorem ($\mathbf{P}^{cc} = \mathbf{NP}^{cc} \cap \mathbf{coNP}^{cc}$)

## Verification Summary

- **File**: `theorems/113-aho-ullman-yannakakis-communication-hierarchy/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.AhoUllmanYannakakis.disjoint_row_or_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.AhoUllmanYannakakis.auy_double_counting_halving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.AhoUllmanYannakakis.auy_cover_disjoint_and_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Disjointness dichotomy and exact bipartite double-counting halving lemma for $\mathbf{P}^{cc} = \mathbf{NP}^{cc} \cap \mathbf{coNP}^{cc}$ |
