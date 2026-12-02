# Fortnow's Time-Space Lower Bound for SAT (Indirect Diagonalization)

## Historical Context

In 1997 (journal version JCSS 2000), **Lance Fortnow** introduced **indirect diagonalization** to prove the first nontrivial time-space tradeoff lower bound for $\mathrm{SAT}$: even though proving $\mathrm{SAT} \notin \mathbf{P}$ or $\mathrm{SAT} \notin \mathbf{L}$ remains open, $\mathrm{SAT}$ cannot simultaneously be solved in near-linear time and subpolynomial space ($\mathrm{SAT} \notin \mathbf{DTISP}(n^c, n^d)$ whenever $c(c + d) < 2$, e.g., $n^{1.4}$ time and polylogarithmic space). Fortnow's technique was subsequently sharpened through a celebrated sequence of papers culminating in **Ryan Williams** (2006/2008), pushing the exponent to $n^{2\cos(\pi/7) - o(1)} \approx n^{1.801}$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.FortnowTimeSpace`), we formalize the complete 3-step indirect diagonalization proof constructively (zero `Classical.choice`):

1. **Snapshot Alternation Trading (`snapshot_simulation_iff`)**:
   For any deterministic transition `step : C → C`,
   $$\mathrm{iterStep}(\mathrm{step}, b \cdot m, c_0) = c_{\mathrm{final}} \iff \exists\,\mathrm{snap} : \mathbb{N} \to C,\; \mathrm{snap}(0) = c_0 \land \mathrm{snap}(b) = c_{\mathrm{final}} \land \forall i < b,\; \mathrm{iterStep}(\mathrm{step}, m, \mathrm{snap}(i)) = \mathrm{snap}(i + 1).$$
   Guessing $b$ configuration snapshots of size $S$ and universally verifying each $m = T / b$-step block places $\mathbf{DTISP}(T, S) \subseteq \mathbf{\Sigma_2 TIME}(b \cdot S + T / b)$.

2. **Exact Rational Exponent Drop (`fortnow_exponent_drop`, `fortnow_polylog_space_witness`, `fortnow_sublinear_space_witness`)**:
   Whenever $c = c_N / D$ and $d = d_N / D$ satisfy $c_N (c_N + d_N) < 2 D^2$ (e.g., $c = 1.4, d = 0$ or $c = 1.3, d = 0.2$), balancing $b \cdot S = T / b$ and eliminating the inner universal quantifier shrinks the $\mathbf{NTIME}$ exponent strictly.

3. **Fortnow's Indirect Diagonalization (`fortnow_time_space_lower_bound`)**:
   Assuming $\mathrm{SAT} \in \mathbf{DTISP}(n^c, n^d)$ with $c(c + d) < 2$, chaining
   $$\mathbf{NTIME}(n^{2 D^2}) \subseteq \mathbf{DTISP}(n^{2 D c_N}, n^{2 D d_N}) \subseteq \mathbf{\Sigma_2 TIME}(n^{D (c_N + d_N)}) \subseteq \mathbf{NTIME}(n^{c_N (c_N + d_N)})$$
   contradicts the Nondeterministic Time Hierarchy Theorem (Theorem 45).

## Proof Structure

1. **Snapshot Equivalence**: Induction on block count $k \le b$ using `iterStep_add` proves `snapshot_simulation_iff`.
2. **Indirect Diagonalization**: Applying `hsat_nt`, `dtisp_to_sigma2`, and `hsat_s2` at $u = 1$ produces an inclusion $\mathbf{NTIME}(2 D^2) \subseteq \mathbf{NTIME}(c_N(c_N + d_N))$ directly contradicting `S.ntime_hierarchy`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms, zero `Classical.choice`**.
- Verified with `lean theorems/55-fortnow-time-space-sat/Theorem.lean` (exit code 0, zero warnings).
