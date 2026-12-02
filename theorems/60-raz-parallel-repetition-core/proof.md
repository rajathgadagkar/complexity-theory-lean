# Raz's Parallel Repetition Theorem & Two-Prover Game Counterexample

## Historical Context

In 1989–1991, **Lance Fortnow** and **Uriel Feige** (and Lovász) discovered a striking phenomenon in two-prover one-round games (`MIP[2, 1]`): unlike single-prover interactive proofs, repeating a two-prover game $k$ times **in parallel** does *not* multiply its value to $\mathrm{val}(G)^k$! In the celebrated 2-bit Fortnow–Feige–Lovász game $G_{\mathrm{FFL}}$, $\mathrm{val}(G_{\mathrm{FFL}}) = 1/2$, yet $\mathrm{val}(G_{\mathrm{FFL}}^{\otimes 2}) = 1/2 > (1/2)^2 = 1/4$. In 1995 (SIAM J. Comput. 1998), **Ran Raz** proved the **Parallel Repetition Theorem** (later simplified by **Thomas Holenstein**, 2007): whenever $\mathrm{val}(G) < 1$, parallel repetition still drives $\mathrm{val}(G^{\otimes k})$ down exponentially as $(1 - \gamma)^k$ for a constant $\gamma > 0$ depending on $\mathrm{val}(G)$ and the answer alphabet size.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.RazParallelRepetition`), we formalize the game-theoretic core **100% constructively** (zero `Classical.choice`):

1. **Parallel Repetition Completeness (`parRep2_completeness`)**:
   If a two-prover game $G$ admits a perfect strategy winning 100% of questions, then the 2-fold parallel repetition `parRep2 G` also admits a perfect product strategy.

2. **Exact Single-Game Value of $G_{\mathrm{FFL}}$ (`ffl_single_game_le_half`)**:
   For the 4-question Fortnow–Feige–Lovász game `fflGame`, **every** deterministic strategy pair `(f, g)` wins at most $2$ out of $4$ questions ($\mathrm{val}(G_{\mathrm{FFL}}) \le 1/2$).

3. **Non-Multiplicativity Witness (`ffl_parallel_game_eq_half`)**:
   In `parRep2 fflGame` (16 question pairs), the explicit correlated strategy `(fflParAlice, fflParBob)` wins **8 out of 16** questions ($\mathrm{val}(G_{\mathrm{FFL}}^{\otimes 2}) \ge 1/2 > 1/4$), verified by pure kernel `rfl` (**zero axioms**)!

4. **Raz's Exponential Decay Recurrence (`raz_exponential_decay`)**:
   Whenever each unconditioned parallel-repetition coordinate contracts the winning probability by factor $(q - p)/q$, after $k$ rounds `wins k * q^k ≤ (q - p)^k * wins 0`.

## Proof Structure

1. **Product Completeness**: `List.filter_eq_self` verifies that product strategies accept every pair in `prodList G.questions G.questions`.
2. **FFL Counterexample**: Exhaustive Boolean case analysis over all $2^8 = 256$ deterministic strategy pairs proves `winCount fflGame f g ≤ 2`, while kernel evaluation proves `winCount (parRep2 fflGame) fflParAlice fflParBob = 8`.
3. **Exponential Decay**: Induction on $k$ proves `raz_exponential_decay`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms, zero `Classical.choice`**.
- Verified with `lean theorems/60-raz-parallel-repetition-core/Theorem.lean` (exit code 0, zero warnings).
