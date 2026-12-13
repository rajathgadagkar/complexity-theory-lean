# Theorem 136: Arrow's Impossibility Theorem & Kalai's Fourier Characterization (1951 / 2002)

## Overview

In 1951, Kenneth Arrow proved that no unanimous social welfare function aggregating individual rankings over three or more alternatives can satisfy Independence of Irrelevant Alternatives (IIA) and always produce transitive (Condorcet-cycle-free) social rankings without being a dictatorship. In 2002, Gil Kalai gave a celebrated Boolean Fourier analysis proof showing that avoiding Condorcet cycles forces 100% of the Fourier energy onto level 1 (`W_1(f) = 1`), where the only Boolean functions are dictatorships.

## Formalized Results (`Theorem.lean`)

1. **Arrow's Impossibility Theorem (`arrow_impossibility_dictator`)**: Every unanimous 3-alternative pairwise aggregator `f : (Fin n → Bool) → Bool` that preserves `NAE` (never creates a Condorcet cycle from rational voter profiles) must be a dictatorship: there exists `d : Fin n` such that `f x = x d` for all `x`.
2. **Structural Consequences (`preservesNAE_odd`, `preservesNAE_monotone`, `preservesNAE_and`)**: Preserving `NAE` together with unanimity forces oddness (`f(!x) = !f(x)`), monotonicity, and closure of winning coalitions under intersection (the ultrafilter property).
3. **Kalai's Dictator Fourier Spectrum (`kalai_dictator_fourier_weight_one`)**: For any dictator `x ↦ x d`, its scaled Fourier coefficient on the singleton `{d}` is `fourierHatScaled f {d} = 2^n` (i.e., $\hat{f}(\{d\}) = 1$), placing 100% of Fourier energy on degree 1 where Kalai's formula $\Pr[\mathrm{NAE}] = \frac{3}{4} - \frac{3}{4}\sum_S (-1/3)^{|S|}\hat{f}(S)^2$ attains probability $1$.

## Proof Strategy

- Derive oddness, monotonicity, and coalition intersection closure from `PreservesNAE f` and `Unanimous f` by instantiating three-profile rational inputs.
- Locate the minimal prefix `k` with `f (prefixVec n k) = true`, intersect `prefixVec n (d + 1)` with `!(prefixVec n d)` to prove the singleton `{d}` is a winning coalition, and conclude `f x = x d` for all `x`.
- Compute the exact scaled Fourier coefficient on `{d}` constructively via `chi_singleton` and `pm_sq`.
