# Proof of Theorem 169: Pointcheval–Stern / Bellare–Neven Forking & Heavy-Row Splitting Lemma

## 1. Theorem Statements

Let $A : \mathrm{Fin}\,R 	o \mathrm{Fin}\,C 	o \mathrm{Bool}$ be an acceptance matrix over $R$ randomness rows and $C$ challenge columns with total accepting entries $T = \sum_{r,c} A(r, c)$.

1. **Heavy-Row Mass Bound (`heavy_mass_lower_bound`)**: Calling a row $r$ *heavy* if its row weight $w(r) \ge 	au$, the total mass inside heavy rows satisfies $\sum_{r 	ext{ heavy}} w(r) \ge T - R \cdot (	au - 1)$ (in particular, $\ge T / 2$ at threshold $	au = \lceil T / (2R) ceil$).
2. **Heavy-Row Existence (`heavy_row_exists`)**: Whenever $T \ge R \cdot 	au$ with $R \ge 1$, there exists a row $r$ with $w(r) \ge 	au$.
3. **Discrete Cauchy–Schwarz (`cauchy_schwarz_nat`)**: $(\sum_{r=0}^{R-1} w(r))^2 \le R \cdot \sum_{r=0}^{R-1} w(r)^2$.
4. **Bellare–Neven Forking Inequality (`forking_cauchy_schwarz`)**: Counting ordered forking pairs $(r, c_1, c_2)$ with $A(r, c_1) = A(r, c_2) = \mathrm{true}$ and $c_1 
e c_2$ yields
   $$
   R \cdot \sum_{r=0}^{R-1} w(r)(w(r) - 1) + R \cdot T \ge T^2,
   $$
   i.e., $\Pr[	ext{fork}] \ge \mathrm{acc}(\mathrm{acc} - 1/C)$ in cleared integer form.

## 2. Proof Architecture

- **Row-Weight Decomposition**: Splitting the sum over rows into heavy ($w(r) \ge 	au$) and light ($w(r) < 	au$) rows directly bounds light-row mass by $R(	au - 1)$.
- **Cauchy–Schwarz on `Nat`**: Proving $2 \sum_{i < j} a_i a_j \le (R - 1) \sum_i a_i^2$ by induction on $R$ via $2ab \le a^2 + b^2$ establishes `cauchy_schwarz_nat` constructively, from which `forking_cauchy_schwarz` follows immediately by rewriting $w(r)^2 = w(r)(w(r)-1) + w(r)$.
