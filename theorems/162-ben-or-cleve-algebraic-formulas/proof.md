# Proof of Theorem 162: Ben-Or–Cleve Algebraic Formulas via 3×3 Iterated Matrix Products

## 1. Theorem Statements

Let $E(p, q, v) = I_3 + v \cdot e_{p,q}$ be the $3 	imes 3$ elementary shear matrix for $p 
e q \in \mathrm{Fin}\,3$.

1. **Commutator Identity (`commutator_identity`)**: For pairwise distinct $p, k, q \in \mathrm{Fin}\,3$ and any $a, b \in \mathbb{Z}$,
   $$
   E(p, k, a)\, E(k, q, b)\, E(p, k, -a)\, E(k, q, -b) = E(p, q, a b).
   $$
2. **Ben-Or–Cleve Correctness (`ben_or_cleve_correct`)**: For every arithmetic formula $arphi$, distinct $p 
e q$, and scale $s \in \mathbb{Z}$,
   $$
   \prod \mathrm{compile}(x, arphi, p, q, s) = E(p, q, s \cdot arphi(x)).
   $$
3. **Length Bound (`ben_or_cleve_length`)**: $|\mathrm{compile}(x, arphi, p, q, s)| \le 4^{\mathrm{depth}(arphi)}$.

## 2. Proof Architecture

- **Elementary Shear Algebra**: Proving `matMul_assoc` and `matMul_elemMat_left` reduces both the additive shear law `elemMat_add` ($E(p,q,a)E(p,q,b) = E(p,q,a+b)$) and the multiplicative `commutator_identity` to exact entrywise integer arithmetic.
- **Recursive Formula Compilation**: Variables and constants emit a single shear matrix; additions concatenate two sub-programs (length $\le 2 \cdot 4^{d-1} \le 4^d$); multiplications choose the unique third register `thirdIdx p q` and emit the 4-factor commutator (length $\le 4 \cdot 4^{d-1} = 4^d$).
