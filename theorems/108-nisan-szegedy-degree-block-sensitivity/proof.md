# Nisan–Szegedy & Query Complexity: Sensitivity, Block Sensitivity & Certificates

## Historical Context

Noam Nisan (1991) and Nisan–Szegedy (1994) established the tight polynomial relations linking **sensitivity** $s(f)$, **block sensitivity** $\mathrm{bs}(f)$, **certificate complexity** $C(f)$, and **deterministic decision tree depth** $D(f)$.

## Proof Walkthrough

1. **Sensitivity $\le$ Block Sensitivity (`sensitivity_le_blockSensitivity`)**:
   - Any nodup list of $s$ sensitive coordinates at $x$ forms a pairwise-disjoint family of $s$ singleton sensitive blocks.

2. **Block Sensitivity $\le$ Certificate Complexity (`blockSensitivity_le_certificate`)**:
   - Every certificate $S$ for $f$ at $x$ must intersect every sensitive block $B$ (`cert_intersects_sensitive_block`). By induction over pairwise-disjoint blocks (erasing each hitting coordinate from $S$), $|Bs| \le |S|$.

3. **Certificate Complexity $\le$ Decision Tree Depth (`certificate_le_decisionTree`)**:
   - The sequence of variables queried along a root-to-leaf path `T.queried x` of any decision tree $T$ computing $f$ is a valid certificate for $f$ at $x$ of length at most `T.depth`.

4. **1-Certificate / 0-Certificate Conflict (`cert_one_zero_conflict`)**:
   - Every 1-certificate $S_1$ at $x_1$ and 0-certificate $S_0$ at $x_0$ must share at least one coordinate $i \in S_1 \cap S_0$ where $x_1(i) \neq x_0(i)$ (otherwise a hybrid input agrees with both), the key hitting-set engine behind $D(f) \le C(f) \cdot \mathrm{bs}(f)$.

## Lean 4 Formalization Mapping

- `flipBlock`, `IsSensitiveBlock`, `PairwiseDisjoint`, `IsSensitiveBlockFamily`, `IsCertificate`, `DTree`.
- `sensitivity_le_blockSensitivity`, `blockSensitivity_le_certificate`, `certificate_le_decisionTree`, `cert_one_zero_conflict`.
