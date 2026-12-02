# Verification Audit — Theorem 18: The Valiant–Vazirani Isolation Lemma

- **File:** `theorems/18-valiant-vazirani-isolation/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.ValiantVazirani.dot_xor_right' depends on axioms: [propext]
'ComplexityTheory.ValiantVazirani.dot_zero_count' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ValiantVazirani.row_zero_count' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ValiantVazirani.row_pair_zero_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ValiantVazirani.hash_zero_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ValiantVazirani.hash_pair_zero_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ValiantVazirani.isolates_count_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ValiantVazirani.valiant_vazirani_isolation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | $\mathbb{F}_2$ inner product balancing, pairwise independence, Bonferroni inclusion-exclusion, and the $1/8$ isolation bound are all proved from first principles. |
| Faithful definitions | Pass | Exact affine hash family $H_{A, b}(x) = A x \oplus b$ over $\mathbb{F}_2^n \to \mathbb{F}_2^k$ with exact integer counting. |
