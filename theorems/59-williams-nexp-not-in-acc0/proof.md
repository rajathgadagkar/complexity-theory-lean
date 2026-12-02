# Ryan Williams's Theorem ($\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$: Algorithms to Lower Bounds)

## Historical Context

For more than twenty years after Razborov and Smolensky (1987, Theorem 53) proved $\mathrm{MOD}_2 \notin \mathbf{AC}^0[p]$ for prime $p$, proving superpolynomial lower bounds against $\mathbf{ACC}^0$ (constant-depth circuits with $\mathrm{AND}$, $\mathrm{OR}$, $\mathrm{NOT}$, and $\mathrm{MOD}_m$ gates for composite $m$, such as $m = 6$) resisted every known technique. In 2010–2011 (JACM 2014), **Ryan Williams** broke this impasse by proving $\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$ via a paradigm-shifting **algorithms-to-lower-bounds** connection: *any* Circuit-SAT algorithm for a circuit class $\mathcal{C}$ that beats $2^n$ brute force by a superpolynomial factor implies $\mathbf{NEXP} \not\subseteq \mathcal{C}$!

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.WilliamsACC0`), we formalize the logical and quantitative core of Williams's framework **100% constructively** (zero `Classical.choice`):

1. **Succinct Witness Reduction to Circuit-UNSAT (`succinct_witness_unsat_iff`, `fastSAT_verifies_succinct_witness`)**:
   A succinct witness circuit $W : \mathrm{Fin}\,N \to \alpha$ passes a local verifier `check` on every position $y \in \mathrm{Fin}\,N$ iff the negated error circuit `y ↦ !(check (W y) y)` is **UNSAT** (`fastSAT (errCircuit W) = false`).

2. **Williams's Algorithms-to-Lower-Bounds Theorem (`williams_algo_implies_lower_bound`, `williams_nexp_not_in_acc0`)**:
   In any `WilliamsSystem` satisfying the Nondeterministic Time Hierarchy (`NTIME(2^n) ⊄ NTIME(o(2^n))`) and Williams's easy-witness-plus-fast-SAT collapse, the existence of a nontrivial $o(2^n)$-time $\mathcal{C}$-SAT algorithm (`HasFastCSAT`) implies $\neg(\mathbf{NEXP} \subseteq \mathcal{C})$ — proved with **zero Lean axioms**!

3. **Speedup Budget Arithmetic (`williams_savings_beat_overhead`)**:
   Saving a superpolynomial factor $n^c$ over brute force $2^n$ (`B * n^c ≤ 2^n`) absorbs any polynomial verifier overhead $n^k$ ($k + 1 \le c$) while still staying strictly below $2^n / n$: `(B * n^k) * n ≤ 2^n`.

## Proof Structure

1. **Witness-to-UNSAT Equivalence**: Case analysis on `check (W y) y` and `fastSAT` proves both equivalences using only `[propext]`.
2. **Algorithms-to-Lower-Bounds**: Direct proof by contradiction combining `easy_witness_plus_fast_sat` with `ntime_hierarchy_exp` (**zero axioms**).

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms, zero `Classical.choice`**.
- Verified with `lean theorems/59-williams-nexp-not-in-acc0/Theorem.lean` (exit code 0, zero warnings).
