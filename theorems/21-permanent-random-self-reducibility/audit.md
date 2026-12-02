# Verification Audit — Theorem 21: Random Self-Reducibility of the Permanent

- **File:** `theorems/21-permanent-random-self-reducibility/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.PermanentRSR.poly_eval_zero_of_many_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PermanentRSR.lagrange_interp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PermanentRSR.perm_line_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PermanentRSR.lipton_random_self_reducibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Ruffini division, Lagrange interpolation, permanent Laplace expansion, and affine-line union bound are proved from first principles over `FinField F`. |
| Faithful definitions | Pass | Exact Lipton (1991) worst-case to average-case permanent reduction over any finite field with $|F| \ge n + 2$. |
