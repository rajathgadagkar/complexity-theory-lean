# $\mathrm{TQBF}$ is $\mathbf{PSPACE}$-Complete & Tree Evaluation Space Recursion

## Historical Context

In 1973, Larry J. Stockmeyer and Albert R. Meyer (*"Word Problems Requiring Exponential Time"*) proved that deciding the truth of a closed Quantified Boolean Formula ($\mathrm{TQBF}$) is $\mathbf{PSPACE}$-complete. Building on Walter Savitch's (1970) divide-and-conquer midpoint reachability recursion, Stockmeyer and Meyer solved a crucial obstacle: a naive recursive formula $\Psi_k(u, v) = \exists w.\; (\Psi_{k-1}(u, w) \land \Psi_{k-1}(w, v))$ doubles in size at every level and explodes to size $2^k$. By introducing universal quantification over a fresh pair of configuration variables $(a, b)$ to reuse a **single** recursive copy of $\Psi_{k-1}(a, b)$, they compressed the formula size from exponential $O(2^k)$ down to linear $O(k \cdot n)$, yielding a polynomial-size reduction for all $2^n$-step computations in space $n$.

## Formalized Statements

All definitions and proofs reside in [`Theorem.lean`](Theorem.lean) under namespace `ComplexityTheory.TQBFPSpace`:

1. **$\mathrm{TQBF} \in \mathbf{PSPACE}$ (Tree Evaluation Space Bound)**:
   - `evalSpace_le_size`: Recursive depth-first evaluation `evalQBF` of any QBF $\varphi$ uses stack space `φ.evalSpace ≤ φ.size` (linear space, hence $\mathbf{PSPACE}$).
2. **Stockmeyer–Meyer Universal-Quantifier Reachability Reduction**:
   - `reachQBF`: Explicit recursive QBF construction for reachability in $\le 2^k$ steps over $n$-bit configurations `Config n := Fin n → Bool`, calling itself only **once** per level via
     $$\exists w.\; \forall a.\; \forall b.\; \big(((a = u \land b = w) \lor (a = w \land b = v)) \implies \mathrm{reachQBF}(k - 1, a, b)\big).$$
   - `reachQBF_size_linear`: Formula size satisfies
     $$|\mathrm{reachQBF}(k)| \le (10n + S_{\mathrm{step}} + 2) + k \cdot (43n + 9),$$
     growing linearly in $k$ (hence $O(n^2 + S_{\mathrm{step}})$ for $k = n$, covering $2^n$ steps).
   - `reachQBF_sound_complete`: Exact bidirectional equivalence between `evalQBF env (reachQBF enc k uBase vBase freshBase) = true` and `ReachPow step k u v`.
   - `tqbf_pspace_hard`: Closed formula `closedReachQBF enc k start target` evaluates to `true` iff `ReachPow step k start target`.

## Proof Walkthrough

### 1. Space-Bounded Tree Evaluation (`evalSpace_le_size`)
Because `evalQBF` evaluates the two subtrees of `and`/`or` and the two Boolean assignments (`false`, `true`) of `forallQ`/`existsQ` sequentially on a reusable stack, `QBF.evalSpace` takes `max` at binary connectives rather than `+`. Structural induction immediately establishes `φ.evalSpace ≤ φ.size`.

### 2. Bit-Vector Block Quantification (`forallVec`, `existsVec`, `eqVec`)
Configurations in $\{0, 1\}^n$ are stored in contiguous variable blocks `[base, base + n)` read by `readBits` and written by `writeBits`. We prove exact disjointness invariance (`readBits_writeBits_disjoint`), block-equality semantics (`evalQBF_eqVec`), and universal/existential block quantification (`evalQBF_forallVec`, `evalQBF_existsVec`).

### 3. Universal-Quantifier Reuse (`reachQBF_sound_complete` & `reachQBF_size_linear`)
At level $k + 1$, `reachQBF` allocates three disjoint $n$-bit blocks $(w, a, b)$ starting at `freshBase` and recurses once on `(a, b)` with `nextFresh = freshBase + 3 * n`. In the forward direction, instantiating the universal quantifiers first with $(a, b) = (u, w)$ and then with $(a, b) = (w, v)$ extracts both halves of the midpoint path; in the reverse direction, the guard forces $(a, b)$ to equal either $(u, w)$ or $(w, v)$, closing both cases from the inductive hypothesis.
