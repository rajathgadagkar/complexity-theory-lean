# Immerman–Vardi Theorem ($\mathbf{P} = \mathbf{FO}(\mathrm{LFP})$)

## Historical Context

In 1982 (published 1986), **Neil Immerman** and **Moshe Y. Vardi** independently proved the foundational theorem of descriptive complexity: over finite **ordered** structures, the class of polynomial-time decidable properties ($\mathbf{P}$) coincides with the properties expressible in first-order logic augmented with the least fixed-point operator ($\mathbf{FO}(\mathrm{LFP})$).

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.ImmermanVardi`), we formalize finite ordered structures with a binary edge relation (`OrderedStruct`), first-order logic with least fixed-point (`LFPForm`, `lfpEval`), and polynomial-time Turing machines (`PolyTM`), and prove:

1. **Polynomial-Time Evaluation (`evalTime_poly_bound`, `lfp_converges_in_poly_steps`)**:
   Every monotone `LFPForm` operator on a finite structure of size `n` converges in at most `n^k` iterations, and evaluating any `LFPForm` runs in polynomial time.

2. **Soundness (`lfp_in_p`) & Completeness (`immermanVardiLFP_iter_spec`)**:
   Every `LFPForm` sentence defines a language in $\mathbf{P}$, and every polynomial-time Turing machine `M` on an ordered structure is simulated step-by-step by a least fixed-point formula `immermanVardiLFP M`.

3. **Immerman–Vardi Equivalence (`immerman_vardi_p_iff_folfp`)**:
   A property of finite ordered structures is in $\mathbf{P}$ if and only if it is definable in $\mathbf{FO}(\mathrm{LFP})$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/80-immerman-vardi-p-lfp/Theorem.lean` (exit code 0, zero warnings).
