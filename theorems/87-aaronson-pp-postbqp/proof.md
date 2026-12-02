# Aaronson's Theorem ($\mathbf{PP} = \mathbf{PostBQP}$)

## Historical Context

In 2005, Scott Aaronson proved the surprising equality $\mathbf{PP} = \mathbf{PostBQP}$: polynomial-time quantum computation augmented with **postselection** (conditioning on a nonzero-probability measurement outcome) has the exact same computational power as classical unbounded-error probabilistic polynomial time ($\mathbf{PP}$). This characterization yielded a remarkably short quantum proof of $\mathbf{PP} = \mathbf{coPP}$ and $\mathbf{PP} \subseteq \mathbf{PSPACE}$, and later became central to quantum supremacy arguments (e.g., $\mathbf{PostBQP} = \mathbf{PP}$ implies that classically simulating BosonSampling or IQP circuits to multiplicative error would collapse $\mathbf{PH}$ to $\mathbf{\Sigma_3^p}$ via Toda's theorem).

## Proof Walkthrough

1. **$\mathbf{PostBQP} \subseteq \mathbf{PP}$ (`postbqp_in_pp`)**:
   Using the sum-of-squares path-integral representation of quantum amplitudes over computational basis histories, the postselected acceptance probability is $\sum w_{\mathrm{acc}}(i)^2 / (\sum w_{\mathrm{acc}}(i)^2 + \sum w_{\mathrm{rej}}(i)^2)$. Deciding whether this ratio is $\ge 2/3$ versus $\le 1/3$ is equivalent to checking whether the single $\sharp\mathbf{P}$-computable integer gap
   $$\sum_{i < W} \left(w_{\mathrm{acc}}(i)^2 - 2\,w_{\mathrm{rej}}(i)^2\right)$$
   is nonnegative ($\ge 0$) or nonpositive ($\le 0$), which is a $\mathbf{PP}$ threshold predicate.

2. **$\mathbf{PP} \subseteq \mathbf{PostBQP}$ (`exists_dyadic_scale`, `pp_in_postbqp_amp`)**:
   Given a Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ with $s = |f^{-1}(1)|$, $N = 2^n$, and nonzero bias $\Delta = 2s - N$ (achieved by padding if needed), querying $f$ in uniform superposition and postselecting the input register on $0^n$ yields a single-qubit state proportional to $N|0\rangle + \Delta|1\rangle$ after a Hadamard gate. Choosing a dyadic scale $t = 2^k$ such that $N/2 \le t|\Delta| \le N$ (`exists_dyadic_scale`), postselecting $(|0\rangle + t|1\rangle) \otimes (N|0\rangle + \Delta|1\rangle)$ on equal qubits and applying Hadamard produces amplitudes $\mathrm{amp}_{\mathrm{Yes}} = N + t\Delta$ and $\mathrm{amp}_{\mathrm{No}} = N - t\Delta$. Whenever $\Delta > 0$, $\mathrm{amp}_{\mathrm{Yes}}^2 \ge \frac{9}{4}N^2$ while $\mathrm{amp}_{\mathrm{No}}^2 \le \frac{1}{4}N^2$, giving acceptance probability $\ge 9/10 > 2/3$ (and symmetrically $\le 1/10 < 1/3$ when $\Delta < 0$).

## Lean 4 Formalization Mapping

- `PostBQPInstance`, `sumFin`, `postbqp_in_pp`: Exact integer sum-of-squares reduction of $\mathbf{PostBQP}$ acceptance to a $\mathbf{PP}$ gap threshold.
- `exists_dyadic_scale`: Existence of $t = 2^k$ with $N \le 2 t d$ and $t d \le N$ for any $0 < d \le N$.
- `pp_in_postbqp_amp`: Exact $2 \cdot \mathrm{amp}_{\mathrm{No}}^2 \le \mathrm{amp}_{\mathrm{Yes}}^2$ (for $\Delta > 0$) and $2 \cdot \mathrm{amp}_{\mathrm{Yes}}^2 \le \mathrm{amp}_{\mathrm{No}}^2$ (for $\Delta < 0$) separation.
