# The Exponential-Length Hadamard PCP (NP ⊆ PCP(poly(n), O(1)))

## Historical Context

The **PCP Theorem** ($\mathbf{NP} = \mathbf{PCP}(O(\log n), O(1))$), proved by **Sanjeev Arora and Shmuel Safra** (1992) and **Sanjeev Arora, Carsten Lund, Rajeev Motwani, Madhu Sudan, and Mario Szegedy** (1992/1998, 2001 Gödel Prize), is one of the deepest achievements of theoretical computer science, establishing hardness of approximation for MAX-3SAT, Clique, and countless combinatorial optimization problems.

The foundational building block of the ALMSS proof is the **Exponential-Length Hadamard PCP**, $\mathbf{NP} \subseteq \mathbf{PCP}(\mathrm{poly}(n), O(1))$: encoding a witness $u \in \mathbb{F}_2^n$ and its outer product $W = u \otimes u \in \mathbb{F}_2^{n \times n}$ via their Walsh–Hadamard tables allows a verifier to check any $\mathbf{NP}$ quadratic-equation system in **$O(1)$ bit queries** using four constant-query tests: (1) **BLR Linearity Testing** (already verified in Theorem 19), (2) **Local Self-Correction**, (3) the **Freivalds Outer-Product Consistency Test**, and (4) a **Random Linear Combination** of the quadratic constraints.

## Mathematical Statements

1. **Local Self-Correction Soundness (`self_correct_soundness`)**:
   If a proof table $f : \mathbb{F}_2^n \to \mathbb{F}_2$ agrees with the linear function $\ell_u(x) = \langle u, x \rangle$ on all but $D = \mathrm{linearDist}(f, u)$ inputs, then for **every** $x \in \mathbb{F}_2^n$, the 2-query self-corrector $f(r) \oplus f(x \oplus r)$ fails to return $\langle u, x \rangle$ on at most $2 D$ choices of $r \in \mathbb{F}_2^n$.
2. **Outer-Product Consistency Test (`outer_product_completeness`, `outer_product_soundness`)**:
   - **Completeness**: If $W = u \otimes u$, then $\langle r, W s \rangle = \langle r, u \rangle \land \langle s, u \rangle$ for **all** $r, s \in \mathbb{F}_2^n$.
   - **Soundness**: If $W \neq u \otimes u$, then $\langle r, W s \rangle \neq \langle r, u \rangle \land \langle s, u \rangle$ on at least $4^n / 4$ pairs $(r, s) \in \mathbb{F}_2^n \times \mathbb{F}_2^n$ (rejection probability $\ge 1/4$).
3. **Random Linear Combination Quadratic-Equation Check (`quad_system_completeness`, `quad_system_soundness`)**:
   Given $m$ quadratic equations $\mathrm{lhs}_k = \mathrm{rhs}_k$:
   - If $\mathrm{lhs} = \mathrm{rhs}$, every $c \in \mathbb{F}_2^m$ accepts ($\langle c, \mathrm{lhs} \rangle = \langle c, \mathrm{rhs} \rangle$).
   - If $\mathrm{lhs} \neq \mathrm{rhs}$, **exactly half** ($2^{m-1}$) of all $c \in \mathbb{F}_2^m$ reject.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- Complements Theorem 19 (`19-blr-linearity-testing`) to complete all constant-query verification primitives of the ALMSS Hadamard PCP.
