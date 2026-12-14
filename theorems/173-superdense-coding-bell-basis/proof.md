# Proof of Theorem 173: Superdense Coding & Bell-Basis Orthonormality

## 1. Theorem Statements

Representing 2-qubit states in `Fin 4 → Int` scaled by $\sqrt{2}$ so all amplitudes are exact integers:

1. **Bell-Basis Orthonormality (`bell_basis_orthonormal`)**: The four Bell states $|\Phi^+angle, |\Psi^+angle, |\Phi^-angle, |\Psi^-angle$ satisfy $\langle B_a, B_b angle = 2 \cdot \delta_{a,b}$.
2. **Alice's Pauli Encoding (`alice_pauli_produces_bell`)**: For every 2-bit message $(b_1, b_2) \in \{0, 1\}^2$, applying Alice's single-qubit gate $(Z^{b_1} X^{b_2} \otimes I)$ to the shared EPR pair $|\Phi^+angle$ produces `bellState b₁ b₂`.
3. **Exact Deterministic Decoding (`superdense_coding_exact`)**: For every $(b_1, b_2)$, Bob's Bell-basis decoder $(\sqrt{2} H \otimes I) \cdot \mathrm{CNOT}$ maps `aliceEncode b₁ b₂ eprPair` to $2 \cdot |b_1 b_2angle$, recovering both classical bits with probability $1$.
4. **Decoder Unitarity (`bobDecode_scales_inner`)**: For all 2-qubit states $u, v$, $\langle \mathrm{bobDecode}(u), \mathrm{bobDecode}(v) angle = 2 \langle u, v angle$.

## 2. Proof Architecture

- **Exact Integer Quantum Algebra**: Scaling $|\Phi^+angle$ and $H$ by $\sqrt{2}$ eliminates all irrational arithmetic while keeping exact inner products and unitarity intact. All four theorems are proved completely constructively (`[propext, Quot.sound]`).
