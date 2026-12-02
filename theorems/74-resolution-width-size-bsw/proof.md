# Ben-Sasson–Wigderson Resolution Width–Size Tradeoff

## Historical Context

In 1999 (Journal of the ACM 2001), **Eli Ben-Sasson** and **Avi Wigderson** proved *"Short Proofs are Narrow — Resolution Made Simple"*, establishing the central width–size tradeoff of propositional proof complexity. For tree-like Resolution, any refutation of a CNF formula $F$ of size $S < 2^d$ can be transformed into a refutation of width at most $w(F) + d$, reducing exponential size lower bounds (e.g. for Pigeonhole Principle or Tseitin formulas) to linear width lower bounds.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.BenSassonWigderson`), we formalize unindexed tree-like Resolution (`ResProof`, `Valid`, `Clause.setWidth`) and prove:

1. **Semantic Soundness (`ResProof.sound`)**:
   Every valid derivation preserves truth under every Boolean assignment $\alpha : \mathbb{N} \to \mathrm{Bool}$.

2. **Restriction Lemma (`restrictProof_spec`)**:
   Restricting a valid proof $P$ by setting literal $\ell := \mathrm{true}$ either witnesses $\ell \in P.\mathrm{concl}$ or produces a valid proof $P'$ from `restrictCNF F ℓ` with `P'.size ≤ P.size` and `P'.width ≤ P.width`.

3. **Lifting Lemma (`liftProof_spec`, `substAxioms_spec`)**:
   Any valid derivation $P$ from `restrictCNF F ℓ` lifts to a valid derivation of $P.\mathrm{concl} \mathbin{++} [\overline{\ell}]$ from $F$ of width at most $\max(F.\mathrm{maxWidth}, P.\mathrm{width} + 1)$; and substituting a derivation of $[\overline{\ell}]$ at restricted axioms preserves width.

4. **BSW Tree-like Width–Size Theorem (`bsw_treelike_width_size`)**:
   For every $s, d \in \mathbb{N}$, CNF $F$, and valid refutation $P$ of $F$ (`P.concl = []`) with $P.\mathrm{size} \le s$ and $P.\mathrm{size} < 2^d$, there exists a valid refutation $P'$ of $F$ with
   $$P'.\mathrm{width} \le F.\mathrm{maxWidth} + d.$$

## Proof Structure

1. **Set-Width Algebra**: Deduplication-based `Clause.setWidth` satisfies monotonicity under subsets (`Clause.setWidth_le_of_subset`) and `+ 1` growth under literal insertion (`Clause.setWidth_cons_le`).
2. **Restriction & Lifting**: `restrictProof` prunes satisfied subtrees and tracks conclusion subsets; `liftProof` re-attaches $\overline{\ell}$ via `findOrig`; `substAxioms` eliminates unit-literal assumptions by resolving against `Px` (or `Nx`).
3. **Strong Induction on Size**: At a final resolution step `res x p n` with $p.\mathrm{size} + n.\mathrm{size} + 1 < 2^{d+1}$, at least one branch (say $p$) has size $< 2^d$. Applying the inductive hypothesis to `restrictProof (.neg x) p` with parameter $d$, lifting to derive $[\mathrm{pos}\,x]$ of width $\le w(F) + d + 1$, and substituting into the narrowed refutation of `restrictCNF F (.pos x)` (parameter $d + 1$) yields total width $\le w(F) + d + 1$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/74-resolution-width-size-bsw/Theorem.lean` (exit code 0, zero warnings).
