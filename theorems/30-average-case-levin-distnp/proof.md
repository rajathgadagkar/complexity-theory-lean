# Average-Case Complexity: Levin's Average-$\mathbf{P}$, $\mathbf{DistNP}$, and Domination

## Historical Context

While worst-case complexity measures the maximum running time over all inputs of length $n$, many applications (notably cryptography and combinatorial optimization) require understanding hardness on *typical* inputs drawn from a distribution $D$. In 1986, Leonid A. Levin (*"Average Case Complete Problems"*) founded structural average-case complexity by identifying a subtle pitfall: naive expected polynomial time ($\mathbb{E}_{x \sim D}[T(x)] \le p(|x|)$) is **not closed under squaring** ($T \mapsto T^2$), meaning that a machine-model simulation with quadratic slowdown (e.g., 2-tape to 1-tape Turing machines) can turn an "average polynomial-time" algorithm into an exponential-time one!

To make average-case polynomial time machine-independent and closed under reductions, Levin introduced **polynomial-on-average** running time ($\exists c \ge 1,\; \mathbb{E}_{x \sim D}[T(x)^{1/c} / |x|] \le 1$), **distributional problems** $(L, D)$ (specifically $\mathbf{DistNP}$), and the **domination** condition for average-case reductions, later developed further by Ben-David, Chor, Goldreich, and Luby (1992) and synthesized in Russell Impagliazzo's famous *"Five Worlds"* survey (1995).

## Formalized Statements

All definitions and proofs reside in [`Theorem.lean`](Theorem.lean) under namespace `ComplexityTheory.AverageCaseLevin`, completely over exact natural numbers (`Nat`) with zero floating-point or real-analysis dependencies:

1. **Failure of Naive Expected Polynomial Time**:
   - `naive_exp_not_closed_under_squaring`: For every $n \ge 1$, the concrete distribution `naiveCounterDist n` and runtime `naiveCounterTime n` satisfy $\mathbb{E}[T] < 2$ yet $\mathbb{E}[T^2] > 2^n$.
2. **Levin's Average Polynomial Time (`LevinAvgPoly`) & Closure Theorems**:
   - `LevinAvgPoly D T c B`: $c \ge 1$ and $\exists f : \alpha \to \mathbb{N}$ with $\forall x,\; T(x) \le f(x)^c$ and $\sum_x w(x) f(x) \le W \cdot B$ (the exact integer formulation of $\mathbb{E}[T(x)^{1/c}] \le B$).
   - `levin_closed_under_power`: $T \in \mathrm{AvgP}(c, B) \implies T^k \in \mathrm{AvgP}(c \cdot k, B)$ for all $k \ge 1$.
   - `levin_closed_under_add`: $T_1 \in \mathrm{AvgP}(c_1, B_1)$ and $T_2 \in \mathrm{AvgP}(c_2, B_2) \implies T_1 + T_2 \in \mathrm{AvgP}(\max(c_1, c_2), B_1 + B_2 + 2)$.
   - `levin_closed_under_mul`: $T_1 \in \mathrm{AvgP}(c_1, B_1)$ and $T_2 \in \mathrm{AvgP}(c_2, B_2) \implies T_1 \cdot T_2 \in \mathrm{AvgP}(c_1 + c_2, B_1 + B_2)$.
3. **Distributional Problems, Domination & Average-Case Reductions**:
   - `dominated_expectation_transfer`: If $D_1$ is $K$-dominated by $D_2$ under $f$, then for every $g : \beta \to \mathbb{N}$,
     $$W_2 \sum_x w_1(x) g(f(x)) \le K \cdot W_1 \sum_y w_2(y) g(y).$$
   - `avgReduction_preserves_levinAvgPoly`: If $P_1$ average-case reduces to $P_2$ with domination factor $K$ and reduction time $T_f \in \mathrm{AvgP}(c_f, B_f)$, and $P_2$ is decided in time $T_2 \in \mathrm{AvgP}(c_2, B_2)$, then $P_1$ is decided in time $T_f(x) + T_2(f(x)) \in \mathrm{AvgP}(\max(c_f, c_2), B_f + K B_2 + 2)$.
   - `domination_trans` & `avgReduction_trans`: Domination composes multiplicatively ($K_1 \cdot K_2$) and average-case reductions are transitive.

## Proof Walkthrough

### 1. Exact Integer Formulation of Levin's Definition
By replacing the real $c$-th root $T(x)^{1/c}$ with an integer witness function $f(x)$ satisfying $T(x) \le f(x)^c$ and $\sum_x w(x) f(x) \le W \cdot B$, all closure laws reduce to elementary `Nat` algebra:
- Power closure uses $(f(x)^c)^k = f(x)^{ck}$.
- Sum closure uses $a^c + b^c \le (a + b)^c$ (`pow_add_le_add_pow`) on $f_1(x) + 1$ and $f_2(x) + 1$.
- Product closure uses $f_1(x)^{c_1} f_2(x)^{c_2} \le (f_1(x) + f_2(x))^{c_1 + c_2}$.

### 2. Fiber Partition & Domination Transfer
`sumList_fiber_partition` rewrites $\sum_{x \in D_1} w_1(x) g(f(x))$ as $\sum_{y \in D_2} \mathrm{pushforwardWeight}(D_1, f, y) \cdot g(y)$. Applying the pointwise domination bound $W_2 \cdot \mathrm{pushforwardWeight}(D_1, f, y) \le K \cdot W_1 \cdot w_2(y)$ term-by-term gives `dominated_expectation_transfer`. Instantiating $g$ with the indicator $\mathbf{1}_{g(y) = z}$ proves `domination_trans`, and combining transfer with `levin_closed_under_add` proves `avgReduction_preserves_levinAvgPoly` and `avgReduction_trans`. Notably, **every single theorem in this module is completely constructive (zero `Classical.choice`)**.
