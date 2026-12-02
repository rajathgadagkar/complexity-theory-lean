# Yao's Minimax Principle & Distributional Query Complexity

## Historical Context

In 1928, **John von Neumann** proved the Minimax Theorem for finite two-player zero-sum games, laying the mathematical foundation of game theory and linear programming duality. Nearly fifty years later, **Andrew Chi-Chih Yao** (1977) recognized that a randomized algorithm playing against an adversarial worst-case input is a zero-sum game, yielding **Yao's Minimax Principle**: the worst-case expected cost of the best randomized algorithm equals the distributional expected cost of the best deterministic algorithm against the hardest input distribution.

Yao's principle is the primary workhorse for proving lower bounds on randomized algorithms across query complexity, communication complexity, streaming, online algorithms, and data structures—turning a daunting quantifier over all randomized algorithms into the far simpler task of constructing one hard input distribution $\mu$ and lower-bounding deterministic algorithms on $\mu$.

## Mathematical Statements

Let `algs` be a finite set of deterministic algorithms, `inputs` a finite set of inputs, `cost : A → X → Nat` a cost matrix, $\rho$ a discrete probability distribution over `algs` (`Dist algs`), and $\mu$ a discrete probability distribution over `inputs` (`Dist inputs`).

1. **Yao's Minimax Principle (`yao_minimax_easy`)**:
   For any rational threshold $\mathrm{num}/\mathrm{den}$ ($\mathrm{den} > 0$), if every deterministic algorithm $a \in \mathrm{algs}$ has expected cost $\ge \mathrm{num}/\mathrm{den}$ under $\mu$, then **every** randomized algorithm $\rho$ incurs expected cost $\ge \mathrm{num}/\mathrm{den}$ on some worst-case input $x^* \in \mathrm{inputs}$.
2. **Saddle-Point Minimax Equilibrium (`saddle_point_minimax`)**:
   If $(\rho^*, \mu^*)$ is a Nash equilibrium with value $V/D$ (no deterministic algorithm beats $V/D$ against $\mu^*$ and no input exceeds $V/D$ against $\rho^*$), then the double expectation $\mathbb{E}_{\rho^*, \mu^*}[\mathrm{cost}]$ equals $V/D$ exactly.
3. **Application — Las Vegas Randomized Query Complexity of $\mathrm{OR}_n$ (`or_det_onehot_sum_ge`, `or_rand_query_lower_bound`)**:
   - Every deterministic decision tree $T$ (`DTree n`) computing $\mathrm{OR}_n$ correctly on $0^n$ and every one-hot input $e_k$ satisfies $2 \sum_{k=0}^{n-1} \mathrm{queries}(T, e_k) \ge n(n+1)$.
   - Applying `yao_minimax_easy` with the uniform distribution over $\{e_0, \dots, e_{n-1}\}$ proves that **every** zero-error randomized algorithm computing $\mathrm{OR}_n$ has worst-case expected query complexity at least $(n + 1) / 2$.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- Uses exact unnormalized integer weights (`Dist supp`) and cleared-denominator expectations with zero floating-point arithmetic.
