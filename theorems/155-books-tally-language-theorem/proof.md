# Proof of Theorem 155: Book's Tally Language Theorem

## 1. Theorem Statements

A language $T \subseteq \{0, 1\}^*$ is a **tally language** (`IsTally T`) if every $w \in T$ consists solely of `true` symbols ($w = 1^{|w|}$).

1. **Non-Uniform Upper Bound (`tally_subset_ppoly`)**: Every tally language $T$ (even undecidable ones) lies in $\mathrm{P}/\mathrm{poly}$ with $1$-bit advice per input length.
2. **Bijective Binary-to-Tally Encoding (`binToNatAux_injective`, `tallyOf_isTally`)**: The canonical binary encoding $x \mapsto 1^{\mathrm{binToNat}(x)}$ is injective and maps every language $L$ to a tally language `TallyOf L`.
3. **Book's Equivalence (`book_tally_iff_e_eq_ne`)**: $\mathrm{E} = \mathrm{NE}$ if and only if every tally language in $\mathrm{NP}$ lies in $\mathrm{P}$.

## 2. Proof Architecture

- **$\mathrm{TALLY} \subseteq \mathrm{P}/\mathrm{poly}$**: For each length $n$, set the single advice bit $a_n = \mathrm{true}$ iff $1^n \in T$. On input $w$, the polynomial-time verifier checks `w.all id && a_{|w|}`; since `eq_replicate_true_of_all_true` proves `w.all id = true ↔ w = replicate |w| true`, this decides $T$ exactly.
- **$\mathrm{E} = \mathrm{NE} \iff \mathrm{NP} \cap \mathrm{TALLY} \subseteq \mathrm{P}$**:
  - ($\Rightarrow$) Given a tally language $T \in \mathrm{NP}$, its binary compression `BinOf T` lies in $\mathrm{NE} = \mathrm{E}$, and expanding back via `tally_from_bin_e` places $T \in \mathrm{P}$.
  - ($\Leftarrow$) Given $L \in \mathrm{NE}$, its unary tally expansion `TallyOf L` lies in $\mathrm{NP} \cap \mathrm{TALLY} \subseteq \mathrm{P}$, and compressing back via `bin_from_tally_p` places $L \in \mathrm{E}$.
