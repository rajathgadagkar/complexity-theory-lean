# Verification Audit — Theorem 12: Weak Karp–Lipton Theorem

- **File:** `theorems/12-weak-karp-lipton/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.WeakKarpLipton.Formula.eval_subst' depends on axioms: [propext]
'ComplexityTheory.WeakKarpLipton.weak_karp_lipton_correct' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.WeakKarpLipton.weak_karp_lipton_lex_min' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero `Classical.choice` | Pass | Entirely constructive executable self-reduction (`findAssignment`) using only `propext` and `Quot.sound`. |
| Faithful definitions | Pass | Exact $n$-step greedy decision-to-search self-reduction of Karp–Lipton (1980), plus lexicographic minimality. |
