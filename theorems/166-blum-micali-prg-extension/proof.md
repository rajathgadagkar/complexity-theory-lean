# Proof of Theorem 166: Blum–Micali PRG Length Extension via Hybrid Argument

## 1. Theorem Statements

Given a 1-bit-stretching generator $G : S 	o \{0, 1\} 	imes S$ and any distinguisher $D : (\mathrm{Fin}\,m 	o \{0, 1\}) 	o \mathrm{Bool}$, define the $m$-step iterated generator $\mathrm{iterPRG}_m(s)$ and the $m + 1$ hybrid distributions $H_0, H_1, \dots, H_m$ replacing the first $k$ output bits with fresh uniform random bits.

1. **Endpoint Identities (`hybrid_zero_eq_prg`, `hybrid_m_eq_uniform`)**: $H_0$ agrees identically with the $m$-bit PRG output distribution, and $H_m$ agrees identically with the uniform distribution on $\{0, 1\}^m$.
2. **Adjacent Hybrid Reduction (`hybrid_step_eq_onebit_dist`)**: For every $k < m$, the difference in acceptance mass between $H_k$ and $H_{k+1}$ equals the exact distinguishing advantage of an explicit single-bit distinguisher $D_k$ against one invocation of $G$.
3. **Blum–Micali Hybrid Bound (`blum_micali_prg_extension`)**: If every single-bit distinguisher has advantage at most $arepsilon$ (in cleared integer counts), then $D$ distinguishes $\mathrm{iterPRG}_m(U_S)$ from $U_m$ with advantage at most $m \cdot arepsilon$.

## 2. Proof Architecture

- **Telescoping Integer Sums**: Defining acceptance counts over finite domains without floating-point arithmetic, we telescope $|H_0 - H_m| \le \sum_{k=0}^{m-1} |H_k - H_{k+1}|$ using the triangle inequality for `Int.natAbs`.
- **Single-Step Reduction**: Fixing the $k$ random prefix bits and feeding the remaining state through $\mathrm{iterPRG}_{m - 1 - k}$ constructs $D_k$ explicitly, proving $|H_k - H_{k+1}| \le arepsilon$ for each $k$ and summing to $m \cdot arepsilon$.
