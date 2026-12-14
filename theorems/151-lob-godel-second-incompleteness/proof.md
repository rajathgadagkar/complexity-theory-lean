# Proof of Theorem 151: Löb's Theorem & Gödel's Second Incompleteness Theorem

## 1. Theorem Statements

In any provability logic system `ProvabilitySystem` satisfying the Hilbert–Bernays–Löb (HBL) derivability conditions (necessitation `hbl1`, distribution `hbl2`, positive introspection `hbl3`) and the diagonal lemma (`diag`):

1. **Löb's Theorem (`lob_theorem`)**: If $T dash (\Box P 	o P)$, then $T dash P$.
2. **Gödel's Second Incompleteness Theorem (`godel_second_incompleteness`)**: If $T$ is consistent ($T 
vdash ot$), then $T 
vdash 
eg \Box ot$ (i.e., $T$ cannot prove its own consistency).
3. **Henkin's Theorem (`henkin_sentence_provable`)**: Any Henkin sentence $H$ satisfying $T dash (H \leftrightarrow \Box H)$ is provable in $T$.

## 2. Proof Architecture

- **Löb's Theorem**: Apply the diagonal lemma to the formula $\Box X 	o P$ to obtain a fixed point $\psi$ with $T dash (\psi \leftrightarrow (\Box \psi 	o P))$. Using `hbl1` and `hbl2`, derive $T dash (\Box \psi 	o \Box(\Box \psi 	o P))$ and $T dash (\Box \psi 	o (\Box\Box \psi 	o \Box P))$. Combining with `hbl3` ($T dash (\Box \psi 	o \Box\Box \psi)$) yields $T dash (\Box \psi 	o \Box P)$, which chains with the hypothesis $T dash (\Box P 	o P)$ to give $T dash (\Box \psi 	o P)$, hence $T dash \psi$. A final application of `hbl1` gives $T dash \Box \psi$, and modus ponens yields $T dash P$.
- **Gödel's Second Incompleteness & Henkin**: Instantiate `lob_theorem` at $P = ot$ to obtain $T dash 
eg\Boxot \implies T dash ot$, and at $P = H$ to immediately derive $T dash H$ from $T dash (\Box H 	o H)$. All three theorems are 100% constructive and depend on **zero axioms**.
