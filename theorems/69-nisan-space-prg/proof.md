# Nisan's Pseudorandom Generator for Space-Bounded Computation

## Historical Context

In 1990 (Combinatorica 1992), **Noam Nisan** published *"Pseudorandom Generators for Space-Bounded Computation"*, constructing an explicit pseudorandom generator that stretches $O(\log^2 n)$ random bits to $n^{O(1)}$ pseudorandom bits indistinguishable from uniform by any randomized log-space machine. Consequently, every randomized log-space algorithm can be simulated deterministically in $O(\log^2 n)$ space: $\mathbf{BPL} \subseteq \mathbf{DSPACE}(\log^2 n)$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.NisanPRG`), we formalize Nisan's recursive generator, error-accumulation recurrence, and $O(\log^2 n)$ seed-space bound constructively (zero `Classical.choice`):

1. **Recursive Hash Composition (`nisanPRG`, `nisanPRG_length`, `nisanPRG_succ`)**:
   Defined by $G_0(x) = [x]$ and $G_{k+1}(x, h :: hs) = G_k(x, hs) \mathbin{\Vert} G_k(h(x), hs)$, producing exactly $2^k$ pseudorandom blocks from `hs.length = k` hash keys.

2. **Doubling-Error Recurrence (`nisan_doubling_error`)**:
   If $\mathrm{err}(0) = 0$ and $\mathrm{err}(k+1) \le 2\,\mathrm{err}(k) + \delta$ at each recursive composition level, then $\mathrm{err}(k) \le (2^k - 1)\delta$ for all $k$.

3. **$\mathbf{BPL}$ Error Control (`nisan_bpl_error_bound`)**:
   Choosing hash key length $s = O(\log n)$ so that $6 \cdot 2^k \delta \le D$ guarantees $6 \cdot \mathrm{err}(k) \le D$ (total distinguishing error $\le 1/6$).

4. **$O(\log^2 n)$ Seed & Space Bound (`nisanSeedBits_eq`)**:
   Storing the initial $s$-bit seed and $k$ hash keys of $s$ bits each requires `nisanSeedBits s k = (k + 1) * s` bits — i.e., $O(\log^2 n)$ space when $k, s = O(\log n)$.

## Proof Structure

1. **Block Count**: Structural induction on `hs : List H` establishes `(nisanPRG applyH x hs).length = 2 ^ hs.length`.
2. **Error Recurrence**: Induction on $k$ using $2(2^k - 1) + 1 = 2^{k+1} - 1$ proves `err k ≤ (2^k - 1) * δ`, from which `nisan_bpl_error_bound` follows by monotonicity.
3. **Seed Complexity**: Induction on $k$ proves `nisanSeedBits s k = (k + 1) * s`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms** (and zero `Classical.choice`).
- Verified with `lean theorems/69-nisan-space-prg/Theorem.lean` (exit code 0, zero warnings).
