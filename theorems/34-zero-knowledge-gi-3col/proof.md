# Zero-Knowledge Proofs for Graph Isomorphism and 3-Colouring

## Historical Context

Zero-knowledge interactive proofs were introduced by **Shafi Goldwasser, Silvio Micali, and Charles Rackoff** (1985), revealing the paradoxical fact that a prover can convince a verifier that a mathematical statement is true while leaking **zero** additional information beyond its validity—formalized via a polynomial-time **simulator** that reproduces the verifier's view without access to the prover or the witness.

In 1986 (full version 1991), **Oded Goldreich, Silvio Micali, and Avi Wigderson** established two landmark protocols:
1. **Graph Isomorphism in Perfect Zero Knowledge ($\mathrm{GI} \in \mathbf{PZK}$)**: Using random graph permutations, the verifier's transcript distribution is **identically equal** to the output of a simulator that never sees the isomorphism $\sigma$.
2. **Graph 3-Colouring in Computational Zero Knowledge ($\mathrm{3COL} \in \mathbf{CZK}$)**: Using randomized colour permutations $\pi \in S_3$ and hiding commitments, the prover convinces the verifier that $G$ is 3-colourable while revealing only a uniformly random ordered pair of distinct colours $(c_1, c_2) \in \{0, 1, 2\}^2$ ($c_1 \neq c_2$) on the queried edge $(u, v)$. Because $\mathrm{3COL}$ is $\mathbf{NP}$-complete, **every language in $\mathbf{NP}$ admits a computational zero-knowledge proof** (assuming one-way functions / commitment schemes exist).

## Mathematical Statements

### Part 1: Graph Isomorphism ($\mathrm{GI} \in \mathbf{PZK}$)
Given graphs $(G_0, G_1)$ with witness $\sigma$ satisfying $\sigma(G_0) = G_1$: the prover samples a random permutation $\rho$, sends $H = \rho(G_0)$, receives a challenge bit $b \in \{0, 1\}$, and replies with $\tau = \rho$ (if $b = 0$) or $\tau = \rho \circ \sigma^{-1}$ (if $b = 1$).
1. **Completeness (`gi_zk_completeness`)**: Whenever $\sigma(G_0) = G_1$, the honest prover's transcript $(H, b, \tau)$ is always accepted ($\tau(G_b) = H$).
2. **Soundness (`gi_zk_soundness`)**: If $G_0 \not\cong G_1$, then for any commitment $H$, at most one challenge bit $b \in \{0, 1\}$ admits an accepting response (soundness error $\le 1/2$).
3. **Perfect Zero Knowledge (`gi_perfect_zero_knowledge`)**: For any challenge bit $b \in \{0, 1\}$ and any transcript $t$, the number of prover coins $\rho$ producing transcript $t$ in the real execution equals the exact number of simulator coins $\tau$ producing $t$ without knowing $\sigma$ (bijection $\rho \mapsto \rho \circ \sigma^{-1}$ for $b = 1$).

### Part 2: Graph 3-Colouring ($\mathrm{3COL} \in \mathbf{CZK}$)
Given a graph $G = (V, E)$ with valid 3-colouring $c : V \to \mathrm{Fin}\;3$: the prover samples a uniformly random colour permutation $\pi \in S_3$ (6 permutations), commits to $\pi \circ c$, receives an edge challenge $e = (u, v) \in E$, and opens $(\pi(c(u)), \pi(c(v)))$.
1. **Completeness (`col3_zk_completeness`)**: If $c$ is a valid 3-colouring, then for every $\pi \in S_3$ and every edge $(u, v) \in E$, $\pi(c(u)) \neq \pi(c(v))$ (acceptance probability $1$).
2. **Soundness (`col3_zk_soundness`)**: If $G$ is not 3-colourable, then for **every** committed colouring $f : V \to \mathrm{Fin}\;3$, at least one edge $e \in E$ is monochromatic ($f(u) = f(v)$), so the verifier rejects with probability at least $1 / |E|$ per round.
3. **Uniform Edge View / Zero Knowledge (`col3_edge_view_uniform`)**: For any two distinct colours $a \neq b \in \mathrm{Fin}\;3$ and any target distinct pair $(x, y)$ with $x \neq y$, **exactly $1$** of the $6$ permutations $\pi \in S_3$ maps $(a, b) \mapsto (x, y)$. Thus the revealed edge colours are uniformly distributed over the $6$ distinct ordered colour pairs, completely independent of the witness $c$.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- Uses explicit finite group operations on `Fin n` permutations and the exact 6-element symmetric group $S_3$ (`s3List`).
