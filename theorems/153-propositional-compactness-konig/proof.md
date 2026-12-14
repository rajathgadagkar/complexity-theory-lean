# Proof of Theorem 153: Propositional Compactness & König's Lemma Core

## 1. Theorem Statements

1. **König's Infinity Lemma (`konig_binary_lemma`)**: Every prefix-closed binary tree $T \subseteq \{0, 1\}^*$ containing nodes of every finite length admits an infinite branch $f : \mathbb{N} 	o \{0, 1\}$ such that $\mathrm{takePrefix}(f, n) \in T$ for all $n$.
2. **Propositional Compactness (`propositional_compactness`)**: A countable family $\Gamma : \mathbb{N} 	o \mathrm{PForm}$ of propositional formulas is simultaneously satisfiable if and only if every finite initial segment $\Gamma(0), \dots, \Gamma(N-1)$ is satisfiable.

## 2. Proof Architecture

- **König's Lemma**: Define `HasArbitraryExtensions T w` ($orall k, \exists u, |u| = k \land w \cdot u \in T$). By `hasArbExt_split`, if $T$ is prefix-closed and $w$ has arbitrarily long extensions, then at least one child $w \cdot 0$ or $w \cdot 1$ also has arbitrarily long extensions. Recursively picking `false` whenever it has arbitrary extensions and `true` otherwise constructs `konigBranch T`, whose finite prefixes all remain in $T$.
- **Propositional Compactness**: Define $T(w)$ to hold iff there exists a truth assignment $ho$ agreeing with $w$ on indices $< |w|$ and satisfying $\Gamma(i)$ for all $i < |w|$. Finite satisfiability implies $T$ has nodes of every length; König's Lemma extracts an infinite branch $f$. Because `PForm.eval_agree` shows $(\Gamma i).\mathrm{eval}$ depends only on variables below $(\Gamma i).\mathrm{varBound}$, taking $n = \max(i+1, (\Gamma i).\mathrm{varBound})$ proves $(\Gamma i).\mathrm{eval}\;f = \mathrm{true}$ for every $i$.
