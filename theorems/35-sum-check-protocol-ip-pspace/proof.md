# The Sum-Check Protocol & Shamir's Theorem (IP = PSPACE)

## Historical Context

In 1989, **Carsten Lund, Lance Fortnow, Howard Karloff, and Noam Nisan** broke through the relativization barrier with **arithmetization**, introducing the **Sum-Check Protocol** to prove $\mathbf{PH} \subseteq \mathbf{P}^{\sharp\mathbf{P}} \subseteq \mathbf{IP}$ (in fact, $\sharp\mathrm{SAT} \in \mathbf{IP}$). Just weeks later, **Adi Shamir** (1990/1992) extended their method to quantified Boolean formulas ($\mathrm{TQBF}$), overcoming exponential intermediate degree blowup via a degree-1 **linearization operator** $L_i$ and proving the landmark characterization $\mathbf{IP} = \mathbf{PSPACE}$ (combining with the upper bound $\mathbf{IP} \subseteq \mathbf{PSPACE}$ in Theorem 32).

## Mathematical Statements

Let $K$ be a finite field (`FinField F`) of size $|F|$, and let $P \in F[X_1, \dots, X_n]$ be an $n$-variable polynomial (`MPoly F n`) of individual degree at most $d$ in every variable (`IndDegLe d P`).

1. **Univariate Root Bound (`upoly_root_bound`)**: Any nonzero univariate polynomial $p \in F[X]$ of degree $\le d$ has at most $d$ roots in $F$ (proved via constructive Ruffini synthetic division).
2. **Sum-Check Completeness (`sumcheck_completeness`)**: When the claimed sum equals $H = \sum_{b \in \{0, 1\}^n} P(b)$, the honest prover (`honestProver K P`) sending $g_i(X) = \sum_{b \in \{0, 1\}^{n-i}} P(r_1, \dots, r_{i-1}, X, b)$ is accepted on **all** $|F|^n$ verifier challenge tuples.
3. **Sum-Check Soundness (`sumcheck_soundness`)**: If $H \neq \sum_{b \in \{0, 1\}^n} P(b)$, then for **every** prover strategy `pr` sending univariate polynomials of degree $\le d$,
   $$|F| \cdot \mathrm{acceptCount}(P, H, \mathrm{pr}) \le n \cdot d \cdot |F|^n,$$
   i.e., the verifier accepts with probability at most $n d / |F|$.
4. **Shamir's Linearization Operator (`shamir_linearization`)**: For any values $f(0), f(1) \in F$, the degree-1 polynomial $L(f)(X) = f(0) + (f(1) - f(0)) X$ satisfies $L(f)(0) = f(0)$ and $L(f)(1) = f(1)$, resetting individual variable degree to $\le 1$ without altering Boolean evaluations.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- Uses recursive multivariate polynomials `MPoly F n` and interactive prover strategies `SCProver F n` indexed by the number of remaining variables.
