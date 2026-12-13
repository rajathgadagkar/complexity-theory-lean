# Proof of Theorem 148: No-Cloning Theorem & Quantum Teleportation Protocol

## 1. Theorem Statements

### Part 1: No-Cloning Theorem (Wootters–Zurek 1982; Dieks 1982)
Let `State2Q` represent 2-qubit integer-scaled amplitude vectors with exact inner product `inner2Q` and tensor product `tensor2Q`.
1. **Inner-Product Multiplicativity (`inner2Q_tensor`)**: $\langle u_1 \otimes v_1, u_2 \otimes v_2 \rangle = \langle u_1, u_2 \rangle \cdot \langle v_1, v_2 \rangle$.
2. **No-Cloning Theorem (`no_cloning_theorem`)**: If $U : \mathrm{State2Q} \to \mathrm{State2Q}$ preserves inner products ($\forall x, y,\, \langle Ux, Uy \rangle = \langle x, y \rangle$), $b = (b_0, b_1)$ is a blank ancilla of squared norm $N$, and $U(\psi \otimes b) = \psi \otimes \psi$ and $U(\phi \otimes b) = \phi \otimes \phi$, then
   $$
   \langle \psi, \phi \rangle = 0 \quad\lor\quad \langle \psi, \phi \rangle = N.
   $$
3. **Concrete Impossibility (`no_cloning_concrete`)**: No inner-product-preserving operator $U$ can clone both $\psi = (3, 4)$ and $\phi = (5, 0)$ (both of squared norm $N = 25$, with $\langle \psi, \phi \rangle = 15 \notin \{0, 25\}$).

### Part 2: Quantum Teleportation Protocol (Bennett et al., 1993)
Starting from an arbitrary 1-qubit state $|\psi\rangle = \alpha |0\rangle + \beta |1\rangle$ tensored with the Bell pair $|00\rangle + |11\rangle$ (`teleportInit α β`), Alice applies $\mathrm{CNOT}_{1\to 2}$ (`applyCNOT12`) followed by Hadamard $H_1$ (`applyH1`, scaled by $\sqrt{2}$ so all amplitudes remain exact integers), measures qubits 1 and 2 obtaining $(m_1, m_2) \in \mathrm{Bool}^2$, and Bob applies the Pauli correction $Z^{m_1} X^{m_2}$ (`bobCorrection`).
4. **Exact Teleportation (`quantum_teleportation_exact`)**: For every $\alpha, \beta \in \mathbb{Z}$ and all 4 Bell measurement outcomes $(m_1, m_2) \in \{\mathrm{false}, \mathrm{true}\}^2$, Bob's post-correction qubit state equals $(\alpha, \beta)$ identically.

## 2. Proof Architecture

- **No-Cloning**: Applying unitarity to $\psi \otimes b$ and $\phi \otimes b$ and rewriting with `inner2Q_tensor` gives $\langle \psi, \phi \rangle^2 = \langle \psi, \phi \rangle \cdot N$, so $\langle \psi, \phi \rangle \cdot (\langle \psi, \phi \rangle - N) = 0$. Integral-domain cancellation (`Int.mul_eq_zero`) yields $\langle \psi, \phi \rangle = 0 \lor \langle \psi, \phi \rangle = N$.
- **Teleportation**: Unfolding `bobCorrection`, `bobPostMeasure`, `applyH1`, `applyCNOT12`, and `teleportInit` and splitting on all four cases of $(m_1, m_2)$ reduces both amplitudes directly to $\alpha$ and $\beta$ via linear arithmetic.
