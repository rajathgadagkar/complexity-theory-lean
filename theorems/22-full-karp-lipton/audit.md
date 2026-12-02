# Verification Audit — Theorem 22: The Full Karp–Lipton Theorem

- **File:** `theorems/22-full-karp-lipton/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.FullKarpLipton.Formula.eval_subst' depends on axioms: [propext]
'ComplexityTheory.FullKarpLipton.searchSAT_complete' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.FullKarpLipton.karp_lipton_quantifier_swap' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.FullKarpLipton.ph_collapse_of_pi2_subset_sigma2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.FullKarpLipton.karp_lipton_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Both `searchSAT_complete` and `karp_lipton_quantifier_swap` are completely constructive (zero `Classical.choice`). |
| Faithful definitions | Pass | Exact self-certifying quantifier swap ($\mathbf{\Pi_2^p} \subseteq \mathbf{\Sigma_2^p}$) and full inductive collapse of $\mathbf{PH}$ to $\mathbf{\Sigma_2^p}$. |
