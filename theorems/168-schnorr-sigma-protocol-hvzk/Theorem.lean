/-!
# Theorem 168: Schnorr Σ-Protocol (Completeness, Special Soundness & HVZK)

In 1989, Claus-Peter Schnorr introduced his 3-round public-coin interactive proof of
knowledge (Σ-protocol) for discrete logarithms, forming the foundation of Schnorr
signatures and modern zero-knowledge protocols.

Given an abstract cyclic group `G` of order `q ≥ 1` with generator `g` (satisfying
`pow 0 = one`, `pow (a + b) = mul (pow a) (pow b)`, `pow q = one`), public key `y = g^x`:
- Prover picks `r : Fin q`, sends commitment `a = g^r`.
- Verifier sends challenge `e : Fin q`.
- Prover responds `z = (r + e * x) mod q`.
- Verifier accepts iff `g^z = a · y^e`.

We formalize all three Σ-protocol security properties in pure Lean 4:
1. `schnorr_completeness`: Every honest prover with witness `x` (`g^x = y`) is accepted
   for every randomness `r` and every challenge `e`.
2. `schnorr_special_soundness`: Given two accepting transcripts `(a, e₁, z₁)` and
   `(a, e₂, z₂)` with the same commitment `a` and invertible challenge difference
   `((e₁ - e₂) * inv) mod q = 1`, the extracted witness `x' = ((z₁ - z₂) * inv) mod q`
   satisfies `g^{x'} = y`.
3. `schnorr_hvzk_simulator`: The simulator `sim(y, e, z) = (g^z · y^{-e}, e, z)` always
   outputs accepting transcripts, and for every fixed `(x, e)` the honest-prover response
   map `r ↦ (r + e * x) mod q` is a bijection on `Fin q` (`hvzk_bijection`), proving
   perfect Honest-Verifier Zero-Knowledge (identical distributions).
-/

namespace ComplexityTheory.SchnorrSigmaProtocol

/-- Abstract cyclic group of order `q` with a generator `g` and integer exponentiation. -/
structure CyclicGroup (G : Type) where
  q : Nat
  hq : 0 < q
  mul : G → G → G
  one : G
  inv : G → G
  pow : Int → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_inv_right : ∀ a, mul a (inv a) = one
  mul_inv_left : ∀ a, mul (inv a) a = one
  pow_zero : pow 0 = one
  pow_add : ∀ a b : Int, pow (a + b) = mul (pow a) (pow b)
  pow_order : pow (q : Int) = one

namespace CyclicGroup

variable {G : Type} (grp : CyclicGroup G)

theorem pow_neg (a : Int) : grp.pow (-a) = grp.inv (grp.pow a) := by
  have h1 : grp.mul (grp.pow a) (grp.pow (-a)) = grp.one := by
    rw [← grp.pow_add]
    have : a + -a = 0 := by omega
    rw [this, grp.pow_zero]
  calc grp.pow (-a)
      = grp.mul grp.one (grp.pow (-a)) := (grp.one_mul _).symm
    _ = grp.mul (grp.mul (grp.inv (grp.pow a)) (grp.pow a)) (grp.pow (-a)) := by
        rw [grp.mul_inv_left]
    _ = grp.mul (grp.inv (grp.pow a)) (grp.mul (grp.pow a) (grp.pow (-a))) :=
        grp.mul_assoc _ _ _
    _ = grp.mul (grp.inv (grp.pow a)) grp.one := by rw [h1]
    _ = grp.inv (grp.pow a) := grp.mul_one _

theorem pow_sub (a b : Int) : grp.pow (a - b) = grp.mul (grp.pow a) (grp.inv (grp.pow b)) := by
  have : a - b = a + (-b) := by omega
  rw [this, grp.pow_add, grp.pow_neg]

theorem pow_mul_nat (a : Int) : ∀ k : Nat, grp.pow (a * (k : Int)) =
    (match k with | 0 => grp.one | _ => grp.pow (a * (k : Int))) := by
  intro k; cases k <;> simp [grp.pow_zero]

/-- `pow (k * q) = one` for all `k : Int`. -/
theorem pow_mul_order_nat : ∀ k : Nat, grp.pow ((k : Int) * (grp.q : Int)) = grp.one
  | 0 => by simp [grp.pow_zero]
  | k + 1 => by
    have h : ((k + 1 : Nat) : Int) * (grp.q : Int) = (k : Int) * (grp.q : Int) + (grp.q : Int) := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    rw [h, grp.pow_add, pow_mul_order_nat k, grp.pow_order, grp.one_mul]

theorem pow_mul_order (k : Int) : grp.pow (k * (grp.q : Int)) = grp.one := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact grp.pow_mul_order_nat n
  · have hpos : 0 ≤ -k := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos
    have hkeq : k = -(n : Int) := by omega
    rw [hkeq, Int.neg_mul, grp.pow_neg, grp.pow_mul_order_nat n]
    -- `inv one = one`
    have hinv1 : grp.inv grp.one = grp.one := by
      calc grp.inv grp.one = grp.mul grp.one (grp.inv grp.one) := (grp.one_mul _).symm
        _ = grp.one := grp.mul_inv_right grp.one
    exact hinv1

/-- Exponents congruent modulo `q` yield the same group element. -/
theorem pow_mod_eq (a b : Int) (h : ∃ k : Int, a - b = k * (grp.q : Int)) :
    grp.pow a = grp.pow b := by
  obtain ⟨k, hk⟩ := h
  have ha : a = b + k * (grp.q : Int) := by omega
  rw [ha, grp.pow_add, grp.pow_mul_order k, grp.mul_one]

/-- Integer exponentiation of an arbitrary group element `y = pow x` by `e : Nat`. -/
def elemPow (grp : CyclicGroup G) (y : G) : Nat → G
  | 0 => grp.one
  | k + 1 => grp.mul (elemPow grp y k) y

theorem elemPow_pow (x : Int) : ∀ k : Nat, grp.elemPow (grp.pow x) k = grp.pow (x * (k : Int))
  | 0 => by simp [elemPow, grp.pow_zero]
  | k + 1 => by
    simp only [elemPow, elemPow_pow x k, Int.natCast_succ, Int.mul_add, Int.mul_one]
    rw [grp.pow_add]

theorem elemPow_mul_comm (x : Int) (k : Nat) :
    grp.elemPow (grp.pow x) k = grp.pow ((k : Int) * x) := by
  rw [elemPow_pow, Int.mul_comm]

theorem mul_left_cancel {a b c : G} (h : grp.mul a b = grp.mul a c) : b = c := by
  calc b = grp.mul grp.one b := (grp.one_mul b).symm
    _ = grp.mul (grp.mul (grp.inv a) a) b := by rw [grp.mul_inv_left]
    _ = grp.mul (grp.inv a) (grp.mul a b) := grp.mul_assoc _ _ _
    _ = grp.mul (grp.inv a) (grp.mul a c) := by rw [h]
    _ = grp.mul (grp.mul (grp.inv a) a) c := (grp.mul_assoc _ _ _).symm
    _ = grp.mul grp.one c := by rw [grp.mul_inv_left]
    _ = c := grp.one_mul c

theorem mul_right_cancel {a b c : G} (h : grp.mul b a = grp.mul c a) : b = c := by
  calc b = grp.mul b grp.one := (grp.mul_one b).symm
    _ = grp.mul b (grp.mul a (grp.inv a)) := by rw [grp.mul_inv_right]
    _ = grp.mul (grp.mul b a) (grp.inv a) := (grp.mul_assoc _ _ _).symm
    _ = grp.mul (grp.mul c a) (grp.inv a) := by rw [h]
    _ = grp.mul c (grp.mul a (grp.inv a)) := grp.mul_assoc _ _ _
    _ = grp.mul c grp.one := by rw [grp.mul_inv_right]
    _ = c := grp.mul_one c

theorem mul_comm_pow (a b : Int) :
    grp.mul (grp.pow a) (grp.pow b) = grp.mul (grp.pow b) (grp.pow a) := by
  rw [← grp.pow_add, ← grp.pow_add, Int.add_comm]

end CyclicGroup

/-! ### Schnorr Σ-Protocol Definitions -/

/-- A 3-round Schnorr transcript `(a, e, z)`. -/
structure Transcript (G : Type) (q : Nat) where
  a : G
  e : Fin q
  z : Fin q

/-- Schnorr verifier: accepts `(a, e, z)` for public key `y` iff `g^z = a · y^e`. -/
def verify {G : Type} (grp : CyclicGroup G) (y : G) (t : Transcript G grp.q) : Prop :=
  grp.pow (t.z.val : Int) = grp.mul t.a (grp.elemPow y t.e.val)

/-- Honest Schnorr prover given secret witness `x : Fin q`, randomness `r : Fin q`,
    and verifier challenge `e : Fin q`. -/
def honestProver {G : Type} (grp : CyclicGroup G) (x r e : Fin grp.q) : Transcript G grp.q :=
  { a := grp.pow (r.val : Int)
    e := e
    z := ⟨(r.val + e.val * x.val) % grp.q, Nat.mod_lt _ grp.hq⟩ }

/-- **Theorem 1 (Completeness)**:
    For any witness `x` with `y = g^x`, any randomness `r`, and any challenge `e`,
    the honest prover's transcript is always accepted by the verifier. -/
theorem schnorr_completeness {G : Type} (grp : CyclicGroup G) (x r e : Fin grp.q) :
    verify grp (grp.pow (x.val : Int)) (honestProver grp x r e) := by
  simp only [verify, honestProver]
  rw [grp.elemPow_mul_comm, ← grp.pow_add]
  apply grp.pow_mod_eq
  let s := r.val + e.val * x.val
  refine ⟨-((s / grp.q : Nat) : Int), ?_⟩
  have hdiv : grp.q * (s / grp.q) + s % grp.q = s := Nat.div_add_mod s grp.q
  have hcast : ((grp.q * (s / grp.q) + s % grp.q : Nat) : Int) = (s : Int) := by rw [hdiv]
  have h1 : (((r.val + e.val * x.val) % grp.q : Nat) : Int) = (s % grp.q : Nat) := rfl
  rw [h1]
  simp only [Int.natCast_add, Int.natCast_mul] at hcast ⊢
  rw [Int.neg_mul, Int.mul_comm ((s / grp.q : Nat) : Int) (grp.q : Int)]
  omega

/-- **Theorem 2 (Special Soundness / Knowledge Extraction)**:
    Given two accepting transcripts `(a, e₁, z₁)` and `(a, e₂, z₂)` with the same
    commitment `a`, public key `y = g^{x_true}` (i.e., `y` lies in the subgroup `⟨g⟩`),
    and a modular inverse `inv : Int` satisfying `((e₁ - e₂) * inv) ≡ 1 (mod q)`,
    the extracted exponent `x' = ((z₁ - z₂) * inv)` satisfies `g^{x'} = y`. -/
theorem schnorr_special_soundness {G : Type} (grp : CyclicGroup G)
    (y : G) (hy : ∃ x0 : Int, y = grp.pow x0)
    (t₁ t₂ : Transcript G grp.q)
    (hSameA : t₁.a = t₂.a)
    (hAcc₁ : verify grp y t₁)
    (hAcc₂ : verify grp y t₂)
    (inv : Int)
    (hInv : ∃ k : Int, ((t₁.e.val : Int) - (t₂.e.val : Int)) * inv - 1 = k * (grp.q : Int)) :
    grp.pow (((t₁.z.val : Int) - (t₂.z.val : Int)) * inv) = y := by
  obtain ⟨x0, rfl⟩ := hy
  simp only [verify] at hAcc₁ hAcc₂
  rw [hSameA] at hAcc₁
  -- From `g^{z₁} = a · g^{e₁ x0}` and `g^{z₂} = a · g^{e₂ x0}`, cancel `a`:
  -- `g^{z₁ - e₁ x0} = a = g^{z₂ - e₂ x0}`
  have ha1 : grp.pow ((t₁.z.val : Int) - (t₁.e.val : Int) * x0) = t₂.a := by
    rw [grp.pow_sub, hAcc₁, grp.elemPow_mul_comm, grp.mul_assoc, grp.mul_inv_right, grp.mul_one]
  have ha2 : grp.pow ((t₂.z.val : Int) - (t₂.e.val : Int) * x0) = t₂.a := by
    rw [grp.pow_sub, hAcc₂, grp.elemPow_mul_comm, grp.mul_assoc, grp.mul_inv_right, grp.mul_one]
  -- Therefore `g^{(z₁ - z₂) - (e₁ - e₂) x0} = one`
  have hdiff : grp.pow (((t₁.z.val : Int) - (t₂.z.val : Int)) -
                        ((t₁.e.val : Int) - (t₂.e.val : Int)) * x0) = grp.one := by
    have heq : ((t₁.z.val : Int) - (t₂.z.val : Int)) - ((t₁.e.val : Int) - (t₂.e.val : Int)) * x0 =
        ((t₁.z.val : Int) - (t₁.e.val : Int) * x0) - ((t₂.z.val : Int) - (t₂.e.val : Int) * x0) := by
      rw [Int.sub_mul]; omega
    rw [heq, grp.pow_sub, ha1, ha2, grp.mul_inv_right]
  -- Raise `g^{d} = one` to any integer power `inv`: `g^{d * inv} = one`
  have hpow_one : ∀ (d m : Int), grp.pow d = grp.one → grp.pow (d * m) = grp.one := by
    intro d m hd
    have hnat : ∀ n : Nat, grp.pow (d * (n : Int)) = grp.one := by
      intro n
      induction n with
      | zero => simp [grp.pow_zero]
      | succ n ih =>
        rw [Int.natCast_succ, Int.mul_add, Int.mul_one, grp.pow_add, ih, hd, grp.one_mul]
    by_cases hm : 0 ≤ m
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm; exact hnat n
    · have hpos : 0 ≤ -m := by omega
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos
      have hmeq : m = -(n : Int) := by omega
      rw [hmeq, Int.mul_neg, grp.pow_neg, hnat n]
      calc grp.inv grp.one = grp.mul grp.one (grp.inv grp.one) := (grp.one_mul _).symm
        _ = grp.one := grp.mul_inv_right grp.one
  have hzero := hpow_one _ inv hdiff
  -- `((z₁ - z₂) - (e₁ - e₂) x0) * inv = (z₁ - z₂) * inv - ((e₁ - e₂) * inv) * x0`
  have hsplit : (((t₁.z.val : Int) - (t₂.z.val : Int)) -
                 ((t₁.e.val : Int) - (t₂.e.val : Int)) * x0) * inv =
      ((t₁.z.val : Int) - (t₂.z.val : Int)) * inv -
      (((t₁.e.val : Int) - (t₂.e.val : Int)) * inv) * x0 := by
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm x0 inv, ← Int.mul_assoc]
  rw [hsplit, grp.pow_sub] at hzero
  have heq_pow : grp.pow (((t₁.z.val : Int) - (t₂.z.val : Int)) * inv) =
      grp.pow ((((t₁.e.val : Int) - (t₂.e.val : Int)) * inv) * x0) := by
    have hmul := congrArg (fun u => grp.mul u (grp.pow ((((t₁.e.val : Int) - (t₂.e.val : Int)) * inv) * x0))) hzero
    simp only [grp.mul_assoc, grp.mul_inv_left, grp.mul_one, grp.one_mul] at hmul
    exact hmul
  rw [heq_pow]
  apply grp.pow_mod_eq
  obtain ⟨k, hk⟩ := hInv
  refine ⟨k * x0, ?_⟩
  have : (((t₁.e.val : Int) - (t₂.e.val : Int)) * inv) * x0 - x0 =
      (((t₁.e.val : Int) - (t₂.e.val : Int)) * inv - 1) * x0 := by
    rw [Int.sub_mul _ 1 x0, Int.one_mul]
  rw [this, hk, Int.mul_assoc, Int.mul_comm (grp.q : Int) x0, ← Int.mul_assoc]

/-! ### Part 3: Perfect Honest-Verifier Zero-Knowledge (HVZK) -/

/-- HVZK simulator: given public key `y`, challenge `e`, and random `z : Fin q`,
    sets `a = g^z · (y^e)^{-1}` without knowing the secret key `x`. -/
def hvzkSimulator {G : Type} (grp : CyclicGroup G) (y : G) (e z : Fin grp.q) :
    Transcript G grp.q :=
  { a := grp.mul (grp.pow (z.val : Int)) (grp.inv (grp.elemPow y e.val))
    e := e
    z := z }

/-- **Theorem 3a (Simulator Acceptance)**:
    Every transcript generated by `hvzkSimulator` is accepted by the verifier. -/
theorem schnorr_hvzk_accepts {G : Type} (grp : CyclicGroup G) (y : G) (e z : Fin grp.q) :
    verify grp y (hvzkSimulator grp y e z) := by
  simp only [verify, hvzkSimulator]
  rw [grp.mul_assoc, grp.mul_inv_left, grp.mul_one]

/-- **Theorem 3b (Perfect HVZK Distribution Identity)**:
    For every fixed secret `x` and challenge `e`, the honest-prover response map
    `r ↦ (r + e * x) mod q` is a bijection on `Fin q`, and for every `z : Fin q`,
    its unique preimage `r` produces the exact same transcript as `hvzkSimulator`. -/
theorem schnorr_hvzk_perfect {G : Type} (grp : CyclicGroup G) (x e : Fin grp.q) :
    ∀ z : Fin grp.q, ∃ r : Fin grp.q,
      honestProver grp x r e = hvzkSimulator grp (grp.pow (x.val : Int)) e z ∧
      ∀ r' : Fin grp.q,
        honestProver grp x r' e = hvzkSimulator grp (grp.pow (x.val : Int)) e z → r' = r := by
  intro z
  let shift := (e.val * x.val) % grp.q
  let rVal := (z.val + grp.q - shift) % grp.q
  have hrLt : rVal < grp.q := Nat.mod_lt _ grp.hq
  let r0 : Fin grp.q := ⟨rVal, hrLt⟩
  have hz_eq : (r0.val + e.val * x.val) % grp.q = z.val := by
    have hsh : shift < grp.q := Nat.mod_lt _ grp.hq
    have h1 : (rVal + shift) % grp.q = z.val := by
      have hmod1 : (rVal + shift) % grp.q = ((z.val + grp.q - shift) + shift) % grp.q := by
        simp only [rVal]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod1]
      have hsub : (z.val + grp.q - shift) + shift = z.val + grp.q := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
    have h2 : (rVal + e.val * x.val) % grp.q = (rVal + shift) % grp.q := by
      simp only [shift]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact h2.trans h1
  refine ⟨r0, ⟨?_, ?_⟩⟩
  · -- Show `honestProver grp x r0 e = hvzkSimulator grp (pow x) e z`
    simp only [honestProver, hvzkSimulator]
    have hzFin : (⟨(r0.val + e.val * x.val) % grp.q, Nat.mod_lt _ grp.hq⟩ : Fin grp.q) = z :=
      Fin.ext hz_eq
    have haEq : grp.pow (r0.val : Int) =
        grp.mul (grp.pow (z.val : Int)) (grp.inv (grp.elemPow (grp.pow (x.val : Int)) e.val)) := by
      rw [grp.elemPow_mul_comm, ← grp.pow_sub]
      apply grp.pow_mod_eq
      let s := r0.val + e.val * x.val
      refine ⟨((s / grp.q : Nat) : Int), ?_⟩
      have hdiv : grp.q * (s / grp.q) + s % grp.q = s := Nat.div_add_mod s grp.q
      have hcast : ((grp.q * (s / grp.q) + s % grp.q : Nat) : Int) = (s : Int) := by rw [hdiv]
      have hz' : (s % grp.q : Nat) = z.val := hz_eq
      rw [hz'] at hcast
      simp only [Int.natCast_add, Int.natCast_mul] at hcast ⊢
      rw [Int.mul_comm ((s / grp.q : Nat) : Int) (grp.q : Int)]
      omega
    rw [hzFin, haEq]
  · -- Uniqueness of `r`
    intro r hr
    have hz_r : (r.val + e.val * x.val) % grp.q = z.val := by
      have := congrArg (fun t => t.z.val) hr
      simpa [honestProver, hvzkSimulator] using this
    have heq_mod : (r.val + e.val * x.val) % grp.q = (r0.val + e.val * x.val) % grp.q :=
      hz_r.trans hz_eq.symm
    -- From `(r + c) % q = (r0 + c) % q` and `r, r0 < q`, deduce `r = r0`
    apply Fin.ext
    have h1 := Nat.div_add_mod (r.val + e.val * x.val) grp.q
    have h2 := Nat.div_add_mod (r0.val + e.val * x.val) grp.q
    have hr1 : r.val < grp.q := r.isLt
    have hr2 : r0.val < grp.q := r0.isLt
    -- `r + c - (r0 + c) = q * (q1 - q2)` implies `q1 = q2` since `|r - r0| < q`
    by_cases hlt : (r.val + e.val * x.val) / grp.q < (r0.val + e.val * x.val) / grp.q
    · have : grp.q * ((r.val + e.val * x.val) / grp.q + 1) ≤ grp.q * ((r0.val + e.val * x.val) / grp.q) :=
        Nat.mul_le_mul_left grp.q hlt
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · by_cases hgt : (r0.val + e.val * x.val) / grp.q < (r.val + e.val * x.val) / grp.q
      · have : grp.q * ((r0.val + e.val * x.val) / grp.q + 1) ≤ grp.q * ((r.val + e.val * x.val) / grp.q) :=
          Nat.mul_le_mul_left grp.q hgt
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      · have heq_div : (r.val + e.val * x.val) / grp.q = (r0.val + e.val * x.val) / grp.q := by omega
        rw [heq_div, heq_mod] at h1
        omega

#print axioms schnorr_completeness
#print axioms schnorr_special_soundness
#print axioms schnorr_hvzk_accepts
#print axioms schnorr_hvzk_perfect

end ComplexityTheory.SchnorrSigmaProtocol
