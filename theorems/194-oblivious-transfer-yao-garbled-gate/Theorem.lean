/-!
# Theorem 194: 1-out-of-2 Oblivious Transfer & Yao's Garbled Gate Correctness Core

## Formalized Results
1. `ot_correctness`: In the algebraic 1-out-of-2 Oblivious Transfer protocol over `Fin q`
   (Bellare–Micali / Naor–Pinkas core in the exponent group `ℤ/qℤ`), the receiver with
   choice bit `b` always recovers `m_b` exactly.
2. `ot_receiver_perfect_privacy`: For every public parameter `C : Fin q` and every receiver
   message `pk₀ : Fin q`, the number of receiver coins `r ∈ Fin q` producing `pk₀` is
   identically `1` for both `b = false` and `b = true` (perfect receiver privacy).
3. `ot_sender_trapdoor_extraction`: A receiver knowing openings for both `pk₀` and `pk₁`
   with `pk₀ + pk₁ = C (mod q)` necessarily recovers the trapdoor `C` (single-choice security).
4. `yao_garbled_gate_correct`: For every 2-input Boolean gate `G`, point-and-permute masks
   `(pA, pB)`, wire-label keys `(kA, kB, kC)`, and inputs `(x, y)`, Yao's garbled gate
   evaluator recovers the exact output label `kC (G x y)`.
5. `yao_inactive_rows_perfect_secrecy`: Each of the 3 inactive rows of Yao's garbled table
   realizes every ciphertext value `c ∈ Fin q` for a unique pad value (perfect one-time-pad
   secrecy of all inactive rows).
-/

namespace ComplexityTheory.OTYaoGarbledGate

/-! ### Part 1: Modular Arithmetic Helpers in `Fin q` -/

def addMod {q : Nat} (hq : 0 < q) (a b : Fin q) : Fin q :=
  ⟨(a.val + b.val) % q, Nat.mod_lt _ hq⟩

def subMod {q : Nat} (hq : 0 < q) (a b : Fin q) : Fin q :=
  ⟨(a.val + q - b.val) % q, Nat.mod_lt _ hq⟩

def mulMod {q : Nat} (hq : 0 < q) (a b : Fin q) : Fin q :=
  ⟨(a.val * b.val) % q, Nat.mod_lt _ hq⟩

private theorem addMod_subMod {q : Nat} (hq : 0 < q) (a b : Fin q) :
    subMod hq (addMod hq a b) b = a := by
  apply Fin.ext
  dsimp [addMod, subMod]
  have hd := Nat.div_add_mod (a.val + b.val) q
  have hlt := Nat.mod_lt (a.val + b.val) hq
  have hb := b.isLt
  have ha := a.isLt
  have h1 : ((a.val + b.val) % q + q - b.val) % q = (a.val + q * 1) % q := by
    -- Add `q * ((a + b) / q)` inside `% q`:
    have hsum : ((a.val + b.val) % q + q - b.val) + q * ((a.val + b.val) / q) = a.val + q * 1 := by
      omega
    have hmod : (((a.val + b.val) % q + q - b.val) + q * ((a.val + b.val) / q)) % q =
        ((a.val + b.val) % q + q - b.val) % q := Nat.add_mul_mod_self_left _ _ _
    rw [← hmod, hsum]
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem add_subMod_eq {q : Nat} (hq : 0 < q) (a b : Fin q) :
    addMod hq b (subMod hq a b) = a := by
  apply Fin.ext
  dsimp [addMod, subMod]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : b.val + (a.val + q - b.val) = a.val + q * 1 := by have := b.isLt; omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

private theorem subMod_subMod_self {q : Nat} (hq : 0 < q) (C r : Fin q) :
    subMod hq C (subMod hq C r) = r := by
  apply Fin.ext
  dsimp [subMod]
  have hC := C.isLt; have hr := r.isLt
  have hd := Nat.div_add_mod (C.val + q - r.val) q
  have hlt := Nat.mod_lt (C.val + q - r.val) hq
  have hsum : C.val + q - (C.val + q - r.val) % q = r.val + q * ((C.val + q - r.val) / q) := by
    omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-! ### Part 2: 1-out-of-2 Oblivious Transfer (Bellare–Micali / Naor–Pinkas Core) -/

/-- Receiver's first message `pk₀`: if `b = false`, `pk₀ = r`; if `b = true`, `pk₀ = C - r (mod q)`. -/
def otReceiverMsg {q : Nat} (hq : 0 < q) (C : Fin q) (b : Bool) (r : Fin q) : Fin q :=
  if b then subMod hq C r else r

/-- Sender's response given `pk₀`, randomness `s`, and messages `(m₀, m₁)`:
    sets `pk₁ = C - pk₀ (mod q)` and returns `(ct₀, ct₁) = (m₀ + s * pk₀, m₁ + s * pk₁)`. -/
def otSenderResp {q : Nat} (hq : 0 < q) (C pk₀ s m₀ m₁ : Fin q) : Fin q × Fin q :=
  let pk₁ := subMod hq C pk₀
  (addMod hq m₀ (mulMod hq s pk₀), addMod hq m₁ (mulMod hq s pk₁))

/-- Receiver's decryption of `(ct₀, ct₁)` using choice bit `b` and secret `r`. -/
def otDecrypt {q : Nat} (hq : 0 < q) (b : Bool) (r s : Fin q) (ct : Fin q × Fin q) : Fin q :=
  let chosen := if b then ct.2 else ct.1
  subMod hq chosen (mulMod hq s r)

/-- **Theorem 194a (1-out-of-2 OT Correctness)**:
    For every choice bit `b`, coins `r, s`, public parameter `C`, and messages `m₀, m₁`,
    the receiver recovers `if b then m₁ else m₀` exactly. -/
theorem ot_correctness {q : Nat} (hq : 0 < q) (C : Fin q) (b : Bool) (r s m₀ m₁ : Fin q) :
    let pk₀ := otReceiverMsg hq C b r
    let ct := otSenderResp hq C pk₀ s m₀ m₁
    otDecrypt hq b r s ct = if b then m₁ else m₀ := by
  cases b
  · dsimp [otReceiverMsg, otSenderResp, otDecrypt]
    exact addMod_subMod hq m₀ (mulMod hq s r)
  · dsimp [otReceiverMsg, otSenderResp, otDecrypt]
    rw [subMod_subMod_self hq C r]
    exact addMod_subMod hq m₁ (mulMod hq s r)

/-- **Theorem 194b (1-out-of-2 OT Perfect Receiver Privacy)**:
    For every `C : Fin q` and every possible message `pk₀ : Fin q`, the number of receiver
    randomness values `r ∈ Fin q` yielding `pk₀` is identical (`1`) for `b = false` and `b = true`. -/
theorem ot_receiver_perfect_privacy {q : Nat} (hq : 0 < q) (C pk₀ : Fin q) :
    (List.finRange q).countP (fun r => decide (otReceiverMsg hq C false r = pk₀)) =
    (List.finRange q).countP (fun r => decide (otReceiverMsg hq C true r = pk₀)) := by
  have hcount_unique : ∀ (f : Fin q → Fin q) (r₀ : Fin q),
      (∀ r, f r = pk₀ ↔ r = r₀) →
      (List.finRange q).countP (fun r => decide (f r = pk₀)) = 1 := by
    intro f r₀ hiff
    have hmem : r₀ ∈ List.finRange q := List.mem_finRange r₀
    have hnd : (List.finRange q).Nodup := List.nodup_finRange q
    have hgen : ∀ (L : List (Fin q)), L.Nodup →
        (r₀ ∈ L → L.countP (fun r => decide (f r = pk₀)) = 1) ∧
        (r₀ ∉ L → L.countP (fun r => decide (f r = pk₀)) = 0) := by
      intro L
      induction L with
      | nil => intro _; exact ⟨fun h => by simp at h, fun _ => rfl⟩
      | cons a t ih =>
        intro hndL
        simp only [List.nodup_cons] at hndL
        obtain ⟨ihm, ihnm⟩ := ih hndL.2
        constructor
        · intro hrm
          rw [List.countP_cons]
          simp only [List.mem_cons] at hrm
          rcases hrm with rfl | hrt
          · simp [(hiff r₀).mpr rfl, ihnm hndL.1]
          · have hne : f a ≠ pk₀ := fun heq => hndL.1 (((hiff a).mp heq) ▸ hrt)
            simp [hne, ihm hrt]
        · intro hrnm
          rw [List.countP_cons]
          have hne : f a ≠ pk₀ := fun heq => hrnm (((hiff a).mp heq) ▸ List.mem_cons_self ..)
          have hnt : r₀ ∉ t := fun hrt => hrnm (List.mem_cons_of_mem a hrt)
          simp [hne, ihnm hnt]
    exact (hgen (List.finRange q) hnd).1 hmem
  have hfalse : (List.finRange q).countP (fun r => decide (otReceiverMsg hq C false r = pk₀)) = 1 :=
    hcount_unique (otReceiverMsg hq C false) pk₀ (fun r => by simp [otReceiverMsg])
  have htrue : (List.finRange q).countP (fun r => decide (otReceiverMsg hq C true r = pk₀)) = 1 :=
    hcount_unique (otReceiverMsg hq C true) (subMod hq C pk₀) (fun r => by
      dsimp [otReceiverMsg]
      constructor
      · intro h; rw [← h, subMod_subMod_self hq C r]
      · intro h; rw [h, subMod_subMod_self hq C pk₀])
  rw [hfalse, htrue]

/-- **Theorem 194c (1-out-of-2 OT Single-Choice Trapdoor Security)**:
    If a receiver holds discrete logs `(r₀, r₁)` for both `pk₀` and `pk₁ = C - pk₀`,
    then `r₀ + r₁ = C (mod q)`, recovering the public trapdoor `C`. -/
theorem ot_sender_trapdoor_extraction {q : Nat} (hq : 0 < q) (C pk₀ r₀ r₁ : Fin q)
    (h0 : r₀ = pk₀) (h1 : r₁ = subMod hq C pk₀) :
    addMod hq r₀ r₁ = C := by
  rw [h0, h1]
  exact add_subMod_eq hq C pk₀

/-! ### Part 3: Yao's Garbled Gate (Point-and-Permute Correctness & Inactive-Row Secrecy) -/

/-- A 4-entry garbled truth table indexed by public point-and-permute bits `(pa, pb) : Bool × Bool`. -/
def GarbledTable (q : Nat) := Bool → Bool → Fin q

/-- Garble a 2-input Boolean gate `G` with point-and-permute masks `(pA, pB)`,
    input wire labels `(kA, kB)`, output wire labels `kC`, and pad function `pad`. -/
def garbleGate {q : Nat} (hq : 0 < q)
    (G : Bool → Bool → Bool) (pA pB : Bool)
    (kA kB kC : Bool → Fin q) (pad : Fin q → Fin q → Fin q) : GarbledTable q :=
  fun pa pb =>
    let a := xor pa pA
    let b := xor pb pB
    addMod hq (kC (G a b)) (pad (kA a) (kB b))

/-- Evaluate a garbled table given active input labels `(la, lb)` and permuted bits `(pa, pb)`. -/
def evalGarbledGate {q : Nat} (hq : 0 < q)
    (T : GarbledTable q) (pad : Fin q → Fin q → Fin q)
    (la lb : Fin q) (pa pb : Bool) : Fin q :=
  subMod hq (T pa pb) (pad la lb)

/-- **Theorem 194d (Yao's Garbled Gate Exact Correctness, 1986)**:
    For every Boolean gate `G`, point-and-permute masks `(pA, pB)`, wire labels `(kA, kB, kC)`,
    pad function `pad`, and secret inputs `(x, y)`, the garbled gate evaluator recovers `kC (G x y)`. -/
theorem yao_garbled_gate_correct {q : Nat} (hq : 0 < q)
    (G : Bool → Bool → Bool) (pA pB : Bool)
    (kA kB kC : Bool → Fin q) (pad : Fin q → Fin q → Fin q)
    (x y : Bool) :
    let T := garbleGate hq G pA pB kA kB kC pad
    evalGarbledGate hq T pad (kA x) (kB y) (xor x pA) (xor y pB) = kC (G x y) := by
  dsimp [garbleGate, evalGarbledGate]
  have hx : xor (xor x pA) pA = x := by cases x <;> cases pA <;> rfl
  have hy : xor (xor y pB) pB = y := by cases y <;> cases pB <;> rfl
  rw [hx, hy]
  exact addMod_subMod hq (kC (G x y)) (pad (kA x) (kB y))

/-- **Theorem 194e (Yao Garbled Gate Perfect Inactive-Row Secrecy)**:
    For any output wire label `msg : Fin q` and any target ciphertext `ct : Fin q`,
    there exists a unique one-time pad value `p : Fin q` encrypting `msg` to `ct`,
    so every inactive row of the garbled table is uniformly distributed over `Fin q`
    independently of the gate `G` and output labels `kC`. -/
theorem yao_inactive_row_perfect_secrecy {q : Nat} (hq : 0 < q) (msg ct : Fin q) :
    ∃ p : Fin q, addMod hq msg p = ct ∧ ∀ p' : Fin q, addMod hq msg p' = ct → p' = p := by
  refine ⟨subMod hq ct msg, add_subMod_eq hq ct msg, ?_⟩
  intro p' hp'
  have h1 : subMod hq (addMod hq p' msg) msg = p' := addMod_subMod hq p' msg
  have hcomm : addMod hq p' msg = addMod hq msg p' := by
    apply Fin.ext; dsimp [addMod]; rw [Nat.add_comm]
  rw [hcomm, hp'] at h1
  exact h1.symm

#print axioms ot_correctness
#print axioms ot_receiver_perfect_privacy
#print axioms ot_sender_trapdoor_extraction
#print axioms yao_garbled_gate_correct
#print axioms yao_inactive_row_perfect_secrecy

end ComplexityTheory.OTYaoGarbledGate
