/-!
# Theorem 192: Pedersen Commitment Scheme (Perfect Hiding & Discrete-Log Binding)

## Formalized Results
1. `pedersen_perfect_hiding`: In a cyclic group of prime order `q` (represented additively
   in `Fin q`, isomorphic to `g^m h^r` with `h = g^α`, `α ≠ 0`), for every pair of messages
   `m₁, m₂ : Fin q` and every commitment `c : Fin q`, there is a unique randomness `r : Fin q`
   opening `c` to `m₁` (and likewise `1` for `m₂`), establishing exact information-theoretic
   perfect hiding.
2. `pedersen_binding_extracts_dlog`: Given any two openings `(m₁, r₁)` and `(m₂, r₂)` of the
   same commitment `c` with `m₁ ≠ m₂`, we have `r₁ ≠ r₂` and the extractor
   `extractDLog q hq m₁ r₁ m₂ r₂` recovers the exact discrete logarithm `α = log_g(h)` in `Fin q`.
-/

namespace ComplexityTheory.PedersenCommitment

/-- A prime modulus `q ≥ 2` with multiplicative inverses for all nonzero residues `< q`. -/
structure PrimeOrder (q : Nat) where
  ge_two : 2 ≤ q
  inv : (a : Nat) → 0 < a → a < q → { b : Nat // b < q ∧ (a * b) % q = 1 }

/-- Pedersen commitment in the exponent group `ℤ/qℤ` (representing `g^m · h^r` where `h = g^α`):
    `commit q α m r = (m + α * r) % q`. -/
def commit (q : Nat) (hq : 0 < q) (α m r : Fin q) : Fin q :=
  ⟨(m.val + α.val * r.val) % q, Nat.mod_lt _ hq⟩

/-- Helper: `(a + b) % q = (a + c) % q` with `b, c < q` implies `b = c`. -/
private theorem mod_add_left_cancel (q a b c : Nat) (hb : b < q) (hc : c < q)
    (h : (a + b) % q = (a + c) % q) : b = c := by
  have hq : 0 < q := by omega
  have h1 : ((a + b) + (q - a % q)) % q = b := by
    have hd := Nat.div_add_mod a q
    have hlt := Nat.mod_lt a hq
    have hsum : (a + b) + (q - a % q) = b + q * (a / q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have h2 : ((a + c) + (q - a % q)) % q = c := by
    have hd := Nat.div_add_mod a q
    have hlt := Nat.mod_lt a hq
    have hsum : (a + c) + (q - a % q) = c + q * (a / q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have h3 : ((a + b) + (q - a % q)) % q = ((a + c) + (q - a % q)) % q := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  rw [h1, h2] at h3
  exact h3

/-- Helper: subtraction modulo `q` for `x, y < q`: `(x + q - y) % q`. -/
def subMod (q : Nat) (x y : Nat) : Nat := (x + q - y) % q

private theorem add_subMod_cancel (q x y : Nat) (_hq : 0 < q) (hx : x < q) (hy : y < q) :
    (y + subMod q x y) % q = x := by
  unfold subMod
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : y + (x + q - y) = x + q * 1 := by omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

private theorem subMod_eq_zero_iff (q x y : Nat) (hq : 0 < q) (hx : x < q) (hy : y < q) :
    subMod q x y = 0 ↔ x = y := by
  unfold subMod
  constructor
  · intro h0
    by_cases hle : y ≤ x
    · have hsum : x + q - y = q + (x - y) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h0
      omega
  · intro hxy; subst hxy
    have hsum : x + q - x = q := by omega
    rw [hsum, Nat.mod_self]

/-- **Theorem 192a (Pedersen Perfect Hiding — Unique Opening Randomness)**:
    For any prime order `q`, any nonzero generator discrete log `α ≠ 0`, any message `m : Fin q`,
    and any target commitment `c : Fin q`, there exists a UNIQUE `r : Fin q` such that
    `commit q _ α m r = c`. -/
theorem pedersen_unique_randomness (q : Nat) (hp : PrimeOrder q) (α m c : Fin q) (hα : α.val ≠ 0) :
    ∃ r : Fin q, commit q (by have := hp.ge_two; omega) α m r = c ∧
      ∀ r' : Fin q, commit q (by have := hp.ge_two; omega) α m r' = c → r' = r := by
  have hq : 0 < q := by have := hp.ge_two; omega
  obtain ⟨αinv, _, hαinv⟩ := hp.inv α.val (Nat.pos_of_ne_zero hα) α.isLt
  let r₀ : Fin q := ⟨(αinv * subMod q c.val m.val) % q, Nat.mod_lt _ hq⟩
  refine ⟨r₀, ?_, ?_⟩
  · apply Fin.ext
    dsimp [commit, r₀]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (α.val * αinv), hαinv, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
    exact add_subMod_cancel q c.val m.val hq c.isLt m.isLt
  · intro r hr
    have hval : (m.val + α.val * r.val) % q = c.val := congrArg Fin.val hr
    have hval0 : (m.val + α.val * r₀.val) % q = c.val := by
      have hEq : (m.val + α.val * r₀.val) % q = (m.val + subMod q c.val m.val) % q := by
        dsimp [r₀]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod (α.val * αinv), hαinv, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
      rw [hEq]
      exact add_subMod_cancel q c.val m.val hq c.isLt m.isLt
    have hmul : (α.val * r.val) % q = (α.val * r₀.val) % q := by
      have h1 : (m.val + (α.val * r.val) % q) % q = (m.val + (α.val * r₀.val) % q) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hval]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hval0]
      exact mod_add_left_cancel q m.val _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) h1
    apply Fin.ext
    have hcancel : ∀ x : Fin q, (αinv * ((α.val * x.val) % q)) % q = x.val := by
      intro x
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm αinv α.val,
          Nat.mul_mod (α.val * αinv), hαinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
    rw [← hcancel r, hmul, hcancel r₀]

/-- **Theorem 192b (Pedersen Perfect Hiding — Identical Commitment Distributions)**:
    For any two messages `m₁, m₂ : Fin q` and any commitment `c : Fin q`, the number of
    randomness values `r ∈ Fin q` mapping `m₁` to `c` equals the number mapping `m₂` to `c`
    (both are exactly `1`, so `Pr_r[commit(m₁, r) = c] = Pr_r[commit(m₂, r) = c] = 1/q`). -/
theorem pedersen_perfect_hiding (q : Nat) (hp : PrimeOrder q) (α m₁ m₂ c : Fin q) (hα : α.val ≠ 0) :
    (List.finRange q).countP (fun r => decide (commit q (by have := hp.ge_two; omega) α m₁ r = c)) =
    (List.finRange q).countP (fun r => decide (commit q (by have := hp.ge_two; omega) α m₂ r = c)) := by
  have hcount1 : ∀ m : Fin q,
      (List.finRange q).countP (fun r => decide (commit q (by have := hp.ge_two; omega) α m r = c)) = 1 := by
    intro m
    obtain ⟨r₀, hr₀, huniq⟩ := pedersen_unique_randomness q hp α m c hα
    have hmem : r₀ ∈ List.finRange q := List.mem_finRange r₀
    have hnd : (List.finRange q).Nodup := List.nodup_finRange q
    have hgen : ∀ (L : List (Fin q)), L.Nodup →
        (r₀ ∈ L → L.countP (fun r => decide (commit q (by have := hp.ge_two; omega) α m r = c)) = 1) ∧
        (r₀ ∉ L → L.countP (fun r => decide (commit q (by have := hp.ge_two; omega) α m r = c)) = 0) := by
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
          · simp [hr₀, ihnm hndL.1]
          · have hne : commit q (by have := hp.ge_two; omega) α m a ≠ c := fun heq =>
              hndL.1 ((huniq a heq) ▸ hrt)
            simp [hne, ihm hrt]
        · intro hrnm
          rw [List.countP_cons]
          have hne : commit q (by have := hp.ge_two; omega) α m a ≠ c := fun heq =>
            hrnm ((huniq a heq) ▸ List.mem_cons_self ..)
          have hnt : r₀ ∉ t := fun hrt => hrnm (List.mem_cons_of_mem a hrt)
          simp [hne, ihnm hnt]
    exact (hgen (List.finRange q) hnd).1 hmem
  rw [hcount1 m₁, hcount1 m₂]

/-- **Theorem 192c (Pedersen Computational Binding — Explicit Discrete-Log Extraction)**:
    Given any two distinct openings `(m₁, r₁)` and `(m₂, r₂)` with `m₁ ≠ m₂` that produce
    the same commitment `commit q _ α m₁ r₁ = commit q _ α m₂ r₂`, we have `r₁ ≠ r₂`, and
    `(subMod q m₁.val m₂.val * (subMod q r₂.val r₁.val)⁻¹) % q = α.val`. -/
theorem pedersen_binding_extracts_dlog (q : Nat) (hp : PrimeOrder q) (α m₁ r₁ m₂ r₂ : Fin q)
    (hbind : commit q (by have := hp.ge_two; omega) α m₁ r₁ =
             commit q (by have := hp.ge_two; omega) α m₂ r₂)
    (hne_m : m₁ ≠ m₂) :
    r₁ ≠ r₂ ∧
    ∃ drinv : Nat, drinv < q ∧ (subMod q r₂.val r₁.val * drinv) % q = 1 ∧
      (subMod q m₁.val m₂.val * drinv) % q = α.val := by
  have hq : 0 < q := by have := hp.ge_two; omega
  have hval : (m₁.val + α.val * r₁.val) % q = (m₂.val + α.val * r₂.val) % q :=
    congrArg Fin.val hbind
  have hne_r : r₁ ≠ r₂ := by
    intro hr; subst hr
    have hcomm : (α.val * r₁.val + m₁.val) % q = (α.val * r₁.val + m₂.val) % q := by
      simpa [Nat.add_comm] using hval
    have hm : m₁.val = m₂.val := mod_add_left_cancel q (α.val * r₁.val) m₁.val m₂.val m₁.isLt m₂.isLt hcomm
    exact hne_m (Fin.ext hm)
  have hdr_ne : subMod q r₂.val r₁.val ≠ 0 := by
    intro h0
    have heq := (subMod_eq_zero_iff q r₂.val r₁.val hq r₂.isLt r₁.isLt).mp h0
    exact hne_r (Fin.ext heq.symm)
  have hdr_lt : subMod q r₂.val r₁.val < q := Nat.mod_lt _ hq
  obtain ⟨drinv, hdrinv_lt, hdrinv⟩ := hp.inv (subMod q r₂.val r₁.val) (Nat.pos_of_ne_zero hdr_ne) hdr_lt
  refine ⟨hne_r, drinv, hdrinv_lt, hdrinv, ?_⟩
  -- Prove `subMod q m₁ m₂ = (α * subMod q r₂ r₁) % q`:
  have hrel : subMod q m₁.val m₂.val = (α.val * subMod q r₂.val r₁.val) % q := by
    -- Add `m₂ + α * r₁` to both sides mod `q`:
    -- LHS + `m₂ + α * r₁` ≡ `m₁ + α * r₁` (mod `q`)
    -- RHS + `m₂ + α * r₁` ≡ `m₂ + α * (r₁ + subMod q r₂ r₁)` ≡ `m₂ + α * r₂` (mod `q`)!
    have hL : ((m₂.val + α.val * r₁.val) + subMod q m₁.val m₂.val) % q =
        (m₁.val + α.val * r₁.val) % q := by
      have hre : (m₂.val + α.val * r₁.val) + subMod q m₁.val m₂.val =
          (m₂.val + subMod q m₁.val m₂.val) + α.val * r₁.val := by omega
      rw [hre, Nat.add_mod, add_subMod_cancel q m₁.val m₂.val hq m₁.isLt m₂.isLt]
      rw [Nat.add_mod m₁.val (α.val * r₁.val), Nat.mod_eq_of_lt m₁.isLt]
    have hR : ((m₂.val + α.val * r₁.val) + (α.val * subMod q r₂.val r₁.val) % q) % q =
        (m₂.val + α.val * r₂.val) % q := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hre : (m₂.val + α.val * r₁.val) + α.val * subMod q r₂.val r₁.val =
          m₂.val + α.val * (r₁.val + subMod q r₂.val r₁.val) := by
        rw [Nat.mul_add]; omega
      rw [hre, Nat.add_mod, Nat.mul_mod, add_subMod_cancel q r₂.val r₁.val hq r₂.isLt r₁.isLt]
      rw [Nat.add_mod m₂.val, Nat.mul_mod α.val, Nat.mod_eq_of_lt r₂.isLt]
    have hEq : ((m₂.val + α.val * r₁.val) + subMod q m₁.val m₂.val) % q =
        ((m₂.val + α.val * r₁.val) + (α.val * subMod q r₂.val r₁.val) % q) % q := by
      rw [hL, hR, hval]
    exact mod_add_left_cancel q (m₂.val + α.val * r₁.val) _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) hEq
  rw [hrel, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
      Nat.mul_mod α.val, hdrinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt α.isLt]

#print axioms pedersen_unique_randomness
#print axioms pedersen_perfect_hiding
#print axioms pedersen_binding_extracts_dlog

end ComplexityTheory.PedersenCommitment
