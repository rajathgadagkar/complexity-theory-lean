# Proof of Theorem 168: Schnorr Sigma Protocol (Completeness, Special Soundness & Perfect HVZK)

## 1. Theorem Statements

Over a finite cyclic group $G$ of prime order $q \ge 2$ with generator $g$ and public key $h = g^x$:

1. **Completeness (`schnorr_completeness`)**: For every nonce $r \in \mathbb{Z}_q$ and challenge $e \in \mathbb{Z}_q$, the honest prover transcript $(a = g^r,\; e,\; z = (r + e x) mod q)$ satisfies $g^z = a \cdot h^e$.
2. **2-Special Soundness (`schnorr_special_soundness`)**: Given two accepting transcripts $(a, e_1, z_1)$ and $(a, e_2, z_2)$ with the same commitment $a$ and distinct challenges $e_1 
e e_2 \in \mathbb{Z}_q$, the extracted witness $x^* = (z_1 - z_2)(e_1 - e_2)^{-1} mod q$ satisfies $g^{x^*} = h$.
3. **Perfect Honest-Verifier Zero-Knowledge (`schnorr_hvzk_accepts`, `schnorr_hvzk_perfect`)**: The simulator $\mathrm{Sim}(e, z) = (g^z h^{-e},\; e,\; z)$ always outputs an accepting transcript, and for every fixed $e \in \mathbb{Z}_q$, the map $r \mapsto (r + ex) mod q$ is a bijection on $\mathrm{Fin}\,q$ transforming the honest transcript distribution identically into the simulated distribution.

## 2. Proof Architecture

- **Prime-Order Modular Arithmetic**: Using Bézout's identity for coprime integers (`Nat.gcd d q = 1` for $0 < d < q$ prime), we construct exact modular inverses in $\mathbb{Z}_q$ to extract $x^*$ from $g^{z_1 - z_2} = h^{e_1 - e_2}$.
- **Perfect HVZK Bijection**: Constructing the explicit inverse $z \mapsto (z + q - (e x mod q)) mod q$ proves a 1-to-1 correspondence between honest prover nonces $r$ and simulator responses $z$, showing identical uniform transcript distributions without knowing $x$.
