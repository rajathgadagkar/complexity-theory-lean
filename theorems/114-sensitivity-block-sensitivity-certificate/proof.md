# Nisan's Certificate Complexity Bound: $C(f) \le \mathrm{bs}(f) \cdot s(f)$ (1991)

## Historical Context

Noam Nisan (1991) proved that certificate complexity is bounded by the product of block sensitivity and sensitivity, $C(f, x) \le \mathrm{bs}(f, x) \cdot s(f)$, a cornerstone of Boolean query complexity.

## Proof Walkthrough

1. **Minimal Sensitive Block Bound (`minimal_block_length_le_sensitivity`)**:
   - If $B$ is a minimal sensitive block for $f$ at $x$, then at $y = \mathrm{flipBlock}(x, B)$, flipping any single $i \in B$ yields `flipBlock x (B.erase i)`, restoring $f(x) \neq f(y)$. Thus every $i \in B$ is sensitive at $y$, forcing $|B| \le s(f)$.

2. **Maximal Family Forms a Certificate (`maximal_family_is_certificate`)**:
   - If $Bs$ is a maximal family of sensitive blocks at $x$ (no sensitive block is disjoint from $S = Bs.\mathrm{flatten}$), then for any $y$ agreeing with $x$ on $S$, the difference set $D = \{i : y_i \neq x_i\}$ is disjoint from $S$, hence insensitive, so $f(y) = f(x)$.

3. **Product Bound (`nisan_cert_le_bs_mul_s`)**:
   - Combining $|Bs| \le b$ and $|B| \le s$ for each $B \in Bs$ yields a certificate $S = Bs.\mathrm{flatten}$ of length at most $b \cdot s$.

## Lean 4 Formalization Mapping

- `flipBlock`, `flipOne`, `IsMinimalSensitiveBlock`, `SensitivityBounded`, `IsCertificate`.
- `minimal_block_length_le_sensitivity`, `maximal_family_is_certificate`, `nisan_cert_le_bs_mul_s`.
