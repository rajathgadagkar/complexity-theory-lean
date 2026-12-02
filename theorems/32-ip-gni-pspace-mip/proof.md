# Interactive Proofs: GNI ∈ IP, IP ⊆ PSPACE, and MIP ⊆ NEXP

## Historical Context

Interactive proof systems (**IP**) were introduced independently in 1985 by **Shafi Goldwasser, Silvio Micali, and Charles Rackoff** (with private verifier coins) and **László Babai** (with public coins, defining **AM**). Soon after, **Oded Goldreich, Silvio Micali, and Avi Wigderson** (1986) gave a celebrated private-coin interactive proof for **Graph Non-Isomorphism** ($\mathrm{GNI} \in \mathbf{IP}$), demonstrating that interaction and randomness can certify statements not known to lie in $\mathbf{NP}$.

In 1988, **Michael Ben-Or, Shafi Goldwasser, Joe Kilian, and Avi Wigderson** introduced multi-prover interactive proofs (**MIP**), where a polynomial-time verifier interacts with two or more non-communicating provers. Remarkably, the upper bounds $\mathbf{IP} \subseteq \mathbf{PSPACE}$ (via depth-first evaluation of the optimal-prover game tree) and $\mathbf{MIP} \subseteq \mathbf{NEXP}$ (by nondeterministically guessing the exponential-size deterministic prover strategies and verifying their exact acceptance probability) were later shown to be **tight**: **Adi Shamir** (1992, building on **Lund–Fortnow–Karloff–Nisan**) proved $\mathbf{IP} = \mathbf{PSPACE}$, and **László Babai, Lance Fortnow, and Carsten Lund** (1991) proved $\mathbf{MIP} = \mathbf{NEXP}$.

## Mathematical Statements

1. **$\mathrm{GNI} \in \mathbf{IP}$ (`gni_ip_completeness`, `gni_ip_soundness`)**:
   Given two $n$-vertex graphs $(G_0, G_1)$, the verifier picks a random bit $b \in \{0, 1\}$ and a random permutation $\pi \in S_n$, sends $H = \pi(G_b)$ to the prover, and accepts iff the prover returns $b' = b$.
   - **Completeness**: If $G_0 \not\cong G_1$, there exists a prover strategy achieving acceptance probability $1$ (on every $(b, \pi)$).
   - **Soundness**: If $G_0 \cong G_1$ via $\sigma$, then for **every** prover strategy $P$, the prover succeeds on exactly half of all $(b, \pi)$ pairs (acceptance probability $= 1/2$).

2. **$\mathbf{IP} \subseteq \mathbf{PSPACE}$ (`evalWithProver_le_opt`, `optAcceptCount_achieved`, `ip_evalSpace_eq_depth`)**:
   Model any $k$-round interactive protocol as a finite alternating game tree (`IPTree`) with verifier random branches (summing acceptance counts) and prover message branches (maximizing over messages).
   - **Optimality**: The recursive value `optAcceptCount T` upper-bounds every prover strategy and is achieved by an explicit optimal prover `optProver T`.
   - **Polynomial Space**: Depth-first evaluation of `optAcceptCount T` uses stack space equal to the tree depth (`evalSpace T = treeDepth T`), placing $\mathbf{IP} \subseteq \mathbf{PSPACE}$.

3. **$\mathbf{MIP} \subseteq \mathbf{NEXP}$ (`mip_in_nexp_witness`)**:
   For any two-prover protocol (`MIPProtocol`), a pair of deterministic strategies $(P_1, P_2)$ achieves acceptance count $\ge \tau$ if and only if there exists a concrete strategy table witness $(w_1, w_2)$ whose exact acceptance count over all verifier coins is $\ge \tau$. Because each prover's strategy table has size $2^{\mathrm{poly}(n)}$, an **NEXP** machine can guess $(w_1, w_2)$ and verify the threshold in exponential time.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- Soundness of GNI is proved via the explicit involution $(b, \pi) \mapsto (\neg b, \pi \circ \sigma^{\pm 1})$ pairing each $(0, \pi)$ with $(1, \pi')$ yielding the identical challenge graph $H$.
