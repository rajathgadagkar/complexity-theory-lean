/-!
# Theorem 175: Gottesman–Knill Theorem (Clifford Simulation in Symplectic GF(2)^{2n})

In 1998, Daniel Gottesman and Emanuel Knill proved that any quantum circuit consisting
exclusively of **Clifford gates** (`H`, `S`, `CNOT`) acting on computational-basis
stabilizer states can be simulated classically in polynomial time by tracking `n`
commuting Pauli stabilizer generators as binary symplectic vectors `(x, z) ∈ GF(2)^{2n}`.

We formalize the complete symplectic Pauli-frame core of the Gottesman–Knill theorem
constructively in pure Lean 4:
1. `sympInner`: Binary symplectic inner product `⟨(x₁, z₁), (x₂, z₂)⟩ = ⨁_i ((x₁ i ∧ z₂ i) ⊕ (z₁ i ∧ x₂ i))`
   characterizing exact commutation (`false`) vs. anticommutation (`true`) of `n`-qubit
   Pauli operators.
2. `cliffordH_preserves_symp`, `cliffordS_preserves_symp`, `cliffordCNOT_preserves_symp`:
   Each Clifford generator (`H`, `S`, `CNOT`) acts as a linear transformation on `GF(2)^{2n}`
   that preserves the symplectic form identically (`⟨U P, U Q⟩ = ⟨P, Q⟩`).
3. `clifford_circuit_preserves_symp` & `clifford_circuit_involutions_and_invertible`:
   Every arbitrary-length Clifford circuit preserves Pauli commutation and group linearity
   (`U(P · Q) = U(P) · U(Q)`) and admits an exact inverse Clifford circuit, proving that
   an `n`-generator commuting stabilizer tableau remains a commuting stabilizer tableau
   throughout arbitrary Clifford evolution.
-/

namespace ComplexityTheory.GottesmanKnill

/-- An `n`-qubit Pauli operator (modulo global phase `{±1, ±i}`) represented in the
    symplectic tableau `GF(2)^{2n}` as `(x, z)` where `x_i = 1` indicates `X_i` and
    `z_i = 1` indicates `Z_i` (both `1` indicates `Y_i`). -/
structure PauliVec (n : Nat) where
  x : Fin n → Bool
  z : Fin n → Bool

/-- Pauli multiplication (modulo phase) is componentwise XOR in `GF(2)^{2n}`. -/
def pauliMul {n : Nat} (p q : PauliVec n) : PauliVec n where
  x := fun i => xor (p.x i) (q.x i)
  z := fun i => xor (p.z i) (q.z i)

/-- XOR over `Fin n`. -/
def finXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f =>
    xor (f ⟨0, Nat.zero_lt_succ n⟩)
        (finXor (fun i : Fin n => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩))

theorem finXor_congr {n : Nat} (f g : Fin n → Bool) (h : ∀ i, f i = g i) :
    finXor f = finXor g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finXor]; rw [h]; congr 1; exact ih _ _ (fun i => h _)

theorem finXor_xor {n : Nat} (f g : Fin n → Bool) :
    finXor (fun i => xor (f i) (g i)) = xor (finXor f) (finXor g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finXor, ih]
    cases f ⟨0, Nat.zero_lt_succ n⟩ <;> cases g ⟨0, Nat.zero_lt_succ n⟩ <;>
    cases finXor (fun i : Fin n => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) <;>
    cases finXor (fun i : Fin n => g ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) <;> rfl

theorem finXor_single {n : Nat} (idx : Fin n) (v : Bool) :
    finXor (fun i : Fin n => if i = idx then v else false) = v := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ n ih =>
    cases idx with
    | mk iv hiv =>
      cases iv with
      | zero =>
        simp only [finXor, ↓reduceIte]
        have hz : ∀ {m : Nat}, finXor (fun _ : Fin m => false) = false := by
          intro m; induction m with | zero => rfl | succ m ihm => simp [finXor, ihm]
        rw [finXor_congr _ (fun _ => false) (fun j => by simp), hz]
        cases v <;> rfl
      | succ iv' =>
        simp only [finXor]
        have hne0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨iv' + 1, hiv⟩ := by
          intro e; have := congrArg Fin.val e; simp at this
        simp only [hne0, ↓reduceIte, Bool.false_xor]
        rw [finXor_congr _ (fun j : Fin n => if j = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ then v else false)
          (fun j => by
            by_cases hj : j = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
            · subst hj; simp
            · have hne : (⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ : Fin (n + 1)) ≠ ⟨iv' + 1, hiv⟩ := by
                intro e; apply hj; exact Fin.ext (by have := congrArg Fin.val e; simp at this; omega)
              simp [hj, hne])]
        exact ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩

/-- **Binary Symplectic Inner Product**:
    `sympInner p q = false` iff `p` and `q` commute; `true` iff they anticommute. -/
def sympInner {n : Nat} (p q : PauliVec n) : Bool :=
  finXor (fun i : Fin n => xor (p.x i && q.z i) (p.z i && q.x i))

/-- Symplectic inner product is symmetric (`⟨p, q⟩ = ⟨q, p⟩`). -/
theorem sympInner_comm {n : Nat} (p q : PauliVec n) :
    sympInner p q = sympInner q p := by
  apply finXor_congr; intro i
  cases p.x i <;> cases p.z i <;> cases q.x i <;> cases q.z i <;> rfl

/-- Every Pauli operator commutes with itself (`⟨p, p⟩ = false`). -/
theorem sympInner_self {n : Nat} (p : PauliVec n) : sympInner p p = false := by
  have hz : ∀ {m : Nat}, finXor (fun _ : Fin m => false) = false := by
    intro m; induction m with | zero => rfl | succ m ihm => simp [finXor, ihm]
  rw [sympInner, finXor_congr _ (fun _ => false) (fun i => by cases p.x i <;> cases p.z i <;> rfl), hz]

/-! ### Clifford Generators (`H`, `S`, `CNOT`) on Symplectic Tableaux -/

/-- Hadamard gate `H` on qubit `q`: `X_q ↔ Z_q` (swaps `x_q` and `z_q`). -/
def applyH {n : Nat} (q : Fin n) (p : PauliVec n) : PauliVec n where
  x := fun i => if i = q then p.z q else p.x i
  z := fun i => if i = q then p.x q else p.z i

/-- Phase gate `S` on qubit `q`: `X_q ↦ Y_q = i X_q Z_q`, `Z_q ↦ Z_q`, so `z_q ↦ z_q ⊕ x_q`. -/
def applyS {n : Nat} (q : Fin n) (p : PauliVec n) : PauliVec n where
  x := p.x
  z := fun i => if i = q then xor (p.z q) (p.x q) else p.z i

/-- `CNOT` with control `c` and target `t` (`c ≠ t`):
    `X_c ↦ X_c X_t`, `Z_t ↦ Z_c Z_t`, so `x_t ↦ x_t ⊕ x_c` and `z_c ↦ z_c ⊕ z_t`. -/
def applyCNOT {n : Nat} (c t : Fin n) (p : PauliVec n) : PauliVec n where
  x := fun i => if i = t then xor (p.x t) (p.x c) else p.x i
  z := fun i => if i = c then xor (p.z c) (p.z t) else p.z i

/-- **Theorem 1a (`H` Preserves Symplectic Form)**:
    `⟨H_q(p), H_q(p')⟩ = ⟨p, p'⟩`. -/
theorem cliffordH_preserves_symp {n : Nat} (q : Fin n) (p₁ p₂ : PauliVec n) :
    sympInner (applyH q p₁) (applyH q p₂) = sympInner p₁ p₂ := by
  apply finXor_congr; intro i
  by_cases hi : i = q
  · subst hi; simp only [applyH, ↓reduceIte]
    cases p₁.x i <;> cases p₁.z i <;> cases p₂.x i <;> cases p₂.z i <;> rfl
  · simp [applyH, hi]

/-- **Theorem 1b (`S` Preserves Symplectic Form)**:
    `⟨S_q(p), S_q(p')⟩ = ⟨p, p'⟩`. -/
theorem cliffordS_preserves_symp {n : Nat} (q : Fin n) (p₁ p₂ : PauliVec n) :
    sympInner (applyS q p₁) (applyS q p₂) = sympInner p₁ p₂ := by
  apply finXor_congr; intro i
  by_cases hi : i = q
  · subst hi; simp only [applyS, ↓reduceIte]
    cases p₁.x i <;> cases p₁.z i <;> cases p₂.x i <;> cases p₂.z i <;> rfl
  · simp [applyS, hi]

/-- **Theorem 1c (`CNOT` Preserves Symplectic Form)**:
    For `c ≠ t`, `⟨CNOT_{c,t}(p), CNOT_{c,t}(p')⟩ = ⟨p, p'⟩`. -/
theorem cliffordCNOT_preserves_symp {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (p₁ p₂ : PauliVec n) :
    sympInner (applyCNOT c t p₁) (applyCNOT c t p₂) = sympInner p₁ p₂ := by
  -- Difference between new and old summand is `δ` at `c` and `δ` at `t` (where `δ = (x1_c ∧ z2_t) ⊕ (z1_t ∧ x2_c)`),
  -- which cancel identically under `finXor`!
  let δ : Bool := xor (p₁.x c && p₂.z t) (p₁.z t && p₂.x c)
  have hdiff : ∀ i : Fin n,
      xor ((applyCNOT c t p₁).x i && (applyCNOT c t p₂).z i)
          ((applyCNOT c t p₁).z i && (applyCNOT c t p₂).x i) =
      xor (xor (p₁.x i && p₂.z i) (p₁.z i && p₂.x i))
          (xor (if i = c then δ else false) (if i = t then δ else false)) := by
    intro i
    by_cases hic : i = c
    · subst hic
      simp only [applyCNOT, hct, ↓reduceIte, Bool.xor_false, δ]
      cases p₁.x i <;> cases p₁.z i <;> cases p₁.z t <;>
      cases p₂.x i <;> cases p₂.z i <;> cases p₂.z t <;> rfl
    · by_cases hit : i = t
      · subst hit
        have htc : i ≠ c := hic
        simp only [applyCNOT, htc, ↓reduceIte, Bool.false_xor, δ]
        cases p₁.x c <;> cases p₁.x i <;> cases p₁.z i <;>
        cases p₂.x c <;> cases p₂.x i <;> cases p₂.z i <;> rfl
      · simp [applyCNOT, hic, hit]
  rw [sympInner, finXor_congr _ _ hdiff, finXor_xor]
  have hright : finXor (fun i : Fin n => xor (if i = c then δ else false) (if i = t then δ else false)) = false := by
    rw [finXor_xor, finXor_single c δ, finXor_single t δ]
    cases δ <;> rfl
  rw [hright, Bool.xor_false]
  rfl

/-! ### Arbitrary Clifford Circuits: Symplectic Preservation, Linearity & Invertibility -/

/-- A Clifford gate on `n` qubits. -/
inductive CliffordGate (n : Nat) where
  | H (q : Fin n)
  | S (q : Fin n)
  | CNOT (c t : Fin n) (hct : c ≠ t)

/-- Apply a single Clifford gate to a Pauli vector. -/
def applyGate {n : Nat} : CliffordGate n → PauliVec n → PauliVec n
  | .H q, p => applyH q p
  | .S q, p => applyS q p
  | .CNOT c t _, p => applyCNOT c t p

/-- Apply a Clifford circuit (list of gates) to a Pauli vector. -/
def applyCircuit {n : Nat} : List (CliffordGate n) → PauliVec n → PauliVec n
  | [], p => p
  | g :: gs, p => applyCircuit gs (applyGate g p)

/-- **Theorem 2 (Clifford Circuits Preserve Pauli Commutation)**:
    Every Clifford circuit `C` on `n` qubits preserves the symplectic inner product
    `sympInner (applyCircuit C p₁) (applyCircuit C p₂) = sympInner p₁ p₂`. -/
theorem clifford_circuit_preserves_symp {n : Nat} (C : List (CliffordGate n))
    (p₁ p₂ : PauliVec n) :
    sympInner (applyCircuit C p₁) (applyCircuit C p₂) = sympInner p₁ p₂ := by
  induction C generalizing p₁ p₂ with
  | nil => rfl
  | cons g gs ih =>
    simp only [applyCircuit]
    rw [ih]
    cases g with
    | H q => exact cliffordH_preserves_symp q p₁ p₂
    | S q => exact cliffordS_preserves_symp q p₁ p₂
    | CNOT c t hct => exact cliffordCNOT_preserves_symp c t hct p₁ p₂

/-- **Theorem 3 (Clifford Circuits Are GF(2)-Linear Homomorphisms)**:
    Every Clifford circuit `C` respects Pauli multiplication:
    `applyCircuit C (pauliMul p₁ p₂) = pauliMul (applyCircuit C p₁) (applyCircuit C p₂)`. -/
theorem clifford_circuit_linear {n : Nat} (C : List (CliffordGate n))
    (p₁ p₂ : PauliVec n) :
    applyCircuit C (pauliMul p₁ p₂) = pauliMul (applyCircuit C p₁) (applyCircuit C p₂) := by
  have hgate : ∀ (g : CliffordGate n) (a b : PauliVec n),
      applyGate g (pauliMul a b) = pauliMul (applyGate g a) (applyGate g b) := by
    intro g a b
    cases a with
    | mk a_x a_z =>
    cases b with
    | mk b_x b_z =>
    cases g with
    | H q =>
      simp only [applyGate, applyH, pauliMul]
      congr 1 <;> (funext i; by_cases hi : i = q <;> simp [hi])
    | S q =>
      simp only [applyGate, applyS, pauliMul]
      congr 1; funext i; by_cases hi : i = q
      · subst hi; simp only [↓reduceIte]
        cases a_x i <;> cases a_z i <;> cases b_x i <;> cases b_z i <;> rfl
      · simp [hi]
    | CNOT c t _ =>
      simp only [applyGate, applyCNOT, pauliMul]
      congr 1
      · funext i; by_cases hi : i = t
        · subst hi; simp only [↓reduceIte]
          cases a_x i <;> cases a_x c <;> cases b_x i <;> cases b_x c <;> rfl
        · simp [hi]
      · funext i; by_cases hi : i = c
        · subst hi; simp only [↓reduceIte]
          cases a_z i <;> cases a_z t <;> cases b_z i <;> cases b_z t <;> rfl
        · simp [hi]
  induction C generalizing p₁ p₂ with
  | nil => rfl
  | cons g gs ih =>
    simp only [applyCircuit, hgate, ih]

/-- **Theorem 4 (Exact Invertibility of Every Clifford Circuit)**:
    Every Clifford generator (`H`, `S`, `CNOT`) is an involution on `GF(2)^{2n}`
    (since `S² = Z` acts trivially modulo phase!), hence reversing `C` gives its exact
    inverse on the Pauli frame: `applyCircuit C.reverse (applyCircuit C p) = p`. -/
theorem clifford_circuit_invertible {n : Nat} (C : List (CliffordGate n)) (p : PauliVec n) :
    applyCircuit C.reverse (applyCircuit C p) = p := by
  have hgate_inv : ∀ (g : CliffordGate n) (v : PauliVec n),
      applyGate g (applyGate g v) = v := by
    intro g v
    cases v with
    | mk vx vz =>
      cases g with
      | H q =>
        simp only [applyGate, applyH]; congr 1 <;> (funext i; by_cases hi : i = q <;> simp [hi])
      | S q =>
        simp only [applyGate, applyS]; congr 1; funext i; by_cases hi : i = q
        · subst hi; simp only [↓reduceIte]; cases vx i <;> cases vz i <;> rfl
        · simp [hi]
      | CNOT c t hct =>
        have htc : t ≠ c := hct.symm
        simp only [applyGate, applyCNOT]; congr 1
        · funext i; by_cases hi : i = t
          · subst hi; simp only [hct, ↓reduceIte]; cases vx c <;> cases vx i <;> rfl
          · simp [hi]
        · funext i; by_cases hi : i = c
          · subst hi; simp only [htc, ↓reduceIte]; cases vz i <;> cases vz t <;> rfl
          · simp [hi]
  have happend : ∀ (C₁ C₂ : List (CliffordGate n)) (v : PauliVec n),
      applyCircuit (C₁ ++ C₂) v = applyCircuit C₂ (applyCircuit C₁ v) := by
    intro C₁ C₂
    induction C₁ with
    | nil => intro _; rfl
    | cons g gs ih => intro v; simp only [List.cons_append, applyCircuit, ih]
  induction C generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, applyCircuit, happend]
    rw [ih, hgate_inv]

/-- **Stabilizer Group Preservation (Gottesman–Knill Tableau Invariant)**:
    If an `n`-qubit stabilizer tableau `T : Fin n → PauliVec n` is pairwise commuting
    (`∀ i j, sympInner (T i) (T j) = false`), then after any Clifford circuit `C`,
    the classically updated tableau `fun i => applyCircuit C (T i)` remains pairwise
    commuting. -/
theorem stabilizer_tableau_invariant {n : Nat} (T : Fin n → PauliVec n)
    (hComm : ∀ i j : Fin n, sympInner (T i) (T j) = false)
    (C : List (CliffordGate n)) :
    ∀ i j : Fin n, sympInner (applyCircuit C (T i)) (applyCircuit C (T j)) = false := by
  intro i j
  rw [clifford_circuit_preserves_symp]
  exact hComm i j

#print axioms cliffordH_preserves_symp
#print axioms cliffordS_preserves_symp
#print axioms cliffordCNOT_preserves_symp
#print axioms clifford_circuit_preserves_symp
#print axioms clifford_circuit_linear
#print axioms clifford_circuit_invertible
#print axioms stabilizer_tableau_invariant

end ComplexityTheory.GottesmanKnill
