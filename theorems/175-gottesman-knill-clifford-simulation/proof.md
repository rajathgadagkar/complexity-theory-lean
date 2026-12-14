# Proof of Theorem 175: Gottesman–Knill Theorem (Clifford Simulation in Symplectic GF(2)^{2n})

## 1. Theorem Statements

Representing $n$-qubit Pauli operators (modulo global phase) as symplectic binary vectors `(x, z) ∈ GF(2)^{2n}` with commutation form `sympInner p q = ⨁_i ((p.x i ∧ q.z i) ⊕ (p.z i ∧ q.x i))`:

1. **Generator Symplectic Preservation (`cliffordH_preserves_symp`, `cliffordS_preserves_symp`, `cliffordCNOT_preserves_symp`)**: Each Clifford generator (`H`, `S`, `CNOT`) preserves `sympInner` identically.
2. **Circuit Symplectic Preservation (`clifford_circuit_preserves_symp`)**: Every arbitrary-length Clifford circuit `C` preserves Pauli commutation (`sympInner (applyCircuit C p₁) (applyCircuit C p₂) = sympInner p₁ p₂`).
3. **GF(2)-Linearity & Exact Invertibility (`clifford_circuit_linear`, `clifford_circuit_invertible`)**: Every Clifford circuit is a group homomorphism on `pauliMul` and is inverted exactly on the Pauli frame by its reversed gate list `C.reverse`.
4. **Stabilizer Tableau Invariant (`stabilizer_tableau_invariant`)**: Updating an $n$-generator commuting stabilizer tableau under any Clifford circuit preserves pairwise commutation across all $n$ generators.

## 2. Proof Architecture

- **Pointwise & Pairwise Cancellation**: `H` and `S` preserve the symplectic summand at every qubit index individually (`[propext]` only), while `CNOT` introduces an identical cross-term $\delta = (x_{1,c} \wedge z_{2,t}) \oplus (z_{1,t} \wedge x_{2,c})$ at both control $c$ and target $t$, which cancels identically under `finXor` via `finXor_xor` and `finXor_single`.
- **Circuit Induction**: Lifting gate preservation, linearity, and involution (`applyGate g (applyGate g v) = v`) along arbitrary gate lists establishes all circuit-level invariants.
