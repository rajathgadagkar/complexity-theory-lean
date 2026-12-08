# Goldreich–Goldwasser–Micali (GGM) PRF Construction (1986)

## Historical Context

Oded Goldreich, Shafi Goldwasser, and Silvio Micali (1986) showed how to construct a Pseudorandom Function (PRF) family $F_k : \{0,1\}^d \to \{0,1\}^n$ from any length-doubling Pseudorandom Generator $G : \{0,1\}^n \to \{0,1\}^n \times \{0,1\}^n$ by evaluating a depth-$d$ binary tree along the bits of the input $x \in \{0,1\}^d$.

## Proof Walkthrough

1. **GGM Binary-Tree Evaluation (`ggmEval`)**:
   - Starting from a root seed $k$, each bit $b \in \{\mathrm{false}, \mathrm{true}\}$ selects the left half $(G(s))_0$ or right half $(G(s))_1$ of the PRG output until all $d$ bits are consumed.

2. **Hybrid Oracles & Endpoint Identities (`ggmHybrid`, `ggm_hybrid_zero`, `ggm_hybrid_full`)**:
   - For $0 \le j \le d$, `ggmHybrid G R j x` queries a truly random function $R$ on the $j$-bit prefix $x[0..j-1]$ and evaluates the remaining GGM tree on $x[j..d-1]$.
   - At $j = 0$, this is identically `ggmEval G (R []) x` (the GGM PRF). At $j = d$ (for $|x| = d$), it is identically `R x` (a truly random function).

3. **One-Step PRG Substitution (`ggm_hybrid_step_prg`)**:
   - Replacing the random table $R$ at level $j + 1$ by the PRG expansion of $R$ at level $j$ transforms `ggmHybrid G R_next (j + 1) x` identically into `ggmHybrid G R j x` for every input $x$ of length $> j$.

4. **Hybrid Telescoping & Security Reduction (`ggm_security_reduction`)**:
   - Telescoping $H_0 - H_d = \sum_{j < d} (H_j - H_{j+1})$ and averaging over the $d$ tree levels yields an index $j \in \mathrm{Fin}\ d$ satisfying $d \cdot (H_j - H_{j+1}) \ge \Delta$.

## Lean 4 Formalization Mapping

- `PRG`, `ggmEval`, `ggmHybrid`.
- `ggm_hybrid_zero`, `ggm_hybrid_full`, `ggm_hybrid_step_prg`, `ggm_security_reduction`.
