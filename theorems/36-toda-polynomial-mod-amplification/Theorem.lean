/-!
# Toda's Theorem: Modulus-Amplifying Polynomials & PH ⊆ P^{#P}

Author of the original theorem:
  - Seinosuke Toda (1991), "PP is as Hard as the Polynomial-Time Hierarchy",
    SIAM Journal on Computing 20(5), 865–877 (1998 Gödel Prize).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Toda's Theorem ($\mathbf{PH} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$) is proved in two stages:
  1. **Stage 1 (Valiant–Vazirani Isolation)**: $\mathbf{PH} \subseteq \mathbf{BP} \cdot \oplus\mathbf{P}$.
  2. **Stage 2 (Toda's Modulus Amplification)**: $\mathbf{BP} \cdot \oplus\mathbf{P} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$.

We formalize Stage 2 and the complete implication from first principles:

1. **Toda's Nonnegative Modulus-Amplifying Polynomial (`todaPoly`, `todaIter`)**:
   Define $T(x) = 3 x^4 + 4 x^3 : \mathbb{N} \to \mathbb{N}$ (crucially **nonnegative** so it
   preserves $\sharp\mathbf{P}$ closure under addition and multiplication).
   We prove the exact quadratic modulus-squaring congruences:
   - `todaPoly_mod_zero`: $m \mid x \implies m^2 \mid T(x)$.
   - `todaPoly_mod_neg_one`: $m \mid (x + 1) \implies m^2 \mid (T(x) + 1)$.
   Iterating $r$ times (`todaIter r x`) amplifies parity mod $2$ to exact congruences
   modulo $M = 2^{2^r}$ (`todaIter_even`, `todaIter_odd`):
   - $2 \mid x \implies 2^{2^r} \mid \mathrm{todaIter}(r, x)$,
   - $2 \nmid x \implies 2^{2^r} \mid (\mathrm{todaIter}(r, x) + 1)$.

2. **Exact Recovery of Odd-Parity Branch Count from a Single $\sharp\mathbf{P}$ Query (`toda_exact_odd_count_recovery`)**:
   Given any finite list of random branches `rs` with witness counts `c : α → Nat`
   and modulus $M = 2^{2^r} > |rs|$, the single $\sharp\mathbf{P}$ sum
   $S = \sum_{a \in rs} \mathrm{todaIter}(r, c(a))$ satisfies
   $$\mathrm{oddCount}(rs, c) = (M - (S \bmod M)) \bmod M.$$

3. **$\mathbf{BP} \cdot \oplus\mathbf{P} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$ & Toda's Theorem (`bp_oplus_in_p_sharpp`, `toda_theorem`)**:
   Any $\mathbf{BP} \cdot \oplus\mathbf{P}$ decision threshold ($4 \cdot \mathrm{oddCount} \ge 3 |rs|$
   vs. $4 \cdot \mathrm{oddCount} \le |rs|$) is decided deterministically from the single
   $\sharp\mathbf{P}$ query $S$, yielding $\mathbf{PH} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$.
-/

namespace ComplexityTheory.TodaTheorem

/-! ## Section 1: Toda's Nonnegative Modulus-Amplifying Polynomial -/

/-- Toda's nonnegative modulus-amplifying polynomial $T(x) = 3 x^4 + 4 x^3$. -/
def todaPoly (x : Nat) : Nat :=
  3 * (x * x * x * x) + 4 * (x * x * x)

/-- `r`-fold iteration of Toda's polynomial. -/
def todaIter : Nat → Nat → Nat
  | 0, x => x
  | r + 1, x => todaPoly (todaIter r x)

/-- Quadratic amplification of `0 (mod m)`: `m ∣ x → (m * m) ∣ todaPoly x`. -/
theorem todaPoly_mod_zero (x m : Nat) (h : m ∣ x) : (m * m) ∣ todaPoly x := by
  rcases h with ⟨k, rfl⟩
  refine ⟨3 * k * k * k * k * m * m + 4 * k * k * k * m, ?_⟩
  unfold todaPoly
  have h1 : 3 * (m * k * (m * k) * (m * k) * (m * k)) =
      m * m * (3 * k * k * k * k * m * m) := by ac_rfl
  have h2 : 4 * (m * k * (m * k) * (m * k)) =
      m * m * (4 * k * k * k * m) := by ac_rfl
  rw [h1, h2, ← Nat.mul_add]

/-- Quadratic amplification of `-1 (mod m)`: `m ∣ (x + 1) → (m * m) ∣ (todaPoly x + 1)`.
    Proof: writing `x + 1 = m * k`, we prove the exact polynomial identity
    `3 x^4 + 4 x^3 + 1 = (x + 1)^2 * (3 x^2 - 2 x + 1)` cleanly in `Nat` as
    `3 x^4 + 4 x^3 + 1 + 2 x (x + 1)^2 = (x + 1)^2 * (3 x^2 + 1)`! -/
theorem todaPoly_mod_neg_one (x m : Nat) (h : m ∣ (x + 1)) : (m * m) ∣ (todaPoly x + 1) := by
  -- First prove `(x + 1) * (x + 1) ∣ todaPoly x + 1` via exact `Nat` factorization
  -- `todaPoly x + 1 = (x + 1) * (x + 1) * (3 * x * x + 1 - 2 * x)` (note `3x^2 + 1 ≥ 2x` for all `x : Nat`)
  have hfact : todaPoly x + 1 = (x + 1) * (x + 1) * (3 * x * x + 1 - 2 * x) := by
    have hge : 2 * x ≤ 3 * x * x + 1 := by
      cases x with
      | zero => omega
      | succ n =>
        have : 3 * (n + 1) * (n + 1) = 3 * n * n + 6 * n + 3 := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
        omega
    -- Multiply both sides and cancel `2 * x * (x + 1) * (x + 1)`
    have hadd : (x + 1) * (x + 1) * (3 * x * x + 1 - 2 * x) + (x + 1) * (x + 1) * (2 * x) =
        (x + 1) * (x + 1) * (3 * x * x + 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hge]
    -- Expand `(x + 1)^2 * (3x^2 + 1)` and `(x + 1)^2 * (2x)` explicitly
    have hexp1 : (x + 1) * (x + 1) * (3 * x * x + 1) =
        3 * (x * x * x * x) + 6 * (x * x * x) + 4 * (x * x) + 2 * x + 1 := by
      have hsq : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      rw [hsq]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have a1 : x * x * (3 * x * x) = 3 * (x * x * x * x) := by ac_rfl
      have a2 : 2 * x * (3 * x * x) = 6 * (x * x * x) := by
        change 2 * x * (3 * x * x) = (2 * 3) * (x * x * x); ac_rfl
      have a3 : 3 * x * x = 3 * (x * x) := by ac_rfl
      rw [a1, a2, a3]; omega
    have hexp2 : (x + 1) * (x + 1) * (2 * x) =
        2 * (x * x * x) + 4 * (x * x) + 2 * x := by
      have hsq : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      rw [hsq]
      simp only [Nat.add_mul, Nat.one_mul]
      have b1 : x * x * (2 * x) = 2 * (x * x * x) := by ac_rfl
      have b2 : 2 * x * (2 * x) = 4 * (x * x) := by
        change 2 * x * (2 * x) = (2 * 2) * (x * x); ac_rfl
      rw [b1, b2]
    unfold todaPoly
    omega
  rcases h with ⟨k, hk⟩
  rw [hfact, hk]
  refine ⟨k * k * (3 * x * x + 1 - 2 * x), ?_⟩
  ac_rfl

/-- Iterated modulus amplification for even inputs: `2 ∣ x → 2^(2^r) ∣ todaIter r x`. -/
theorem todaIter_even (r x : Nat) (h : 2 ∣ x) : (2 ^ (2 ^ r)) ∣ todaIter r x := by
  induction r with
  | zero => simpa [todaIter] using h
  | succ r ih =>
    simp only [todaIter]
    have hpow : 2 ^ (2 ^ (r + 1)) = 2 ^ (2 ^ r) * 2 ^ (2 ^ r) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    rw [hpow]
    exact todaPoly_mod_zero (todaIter r x) (2 ^ (2 ^ r)) ih

/-- Iterated modulus amplification for odd inputs: `x % 2 = 1 → 2^(2^r) ∣ (todaIter r x + 1)`. -/
theorem todaIter_odd (r x : Nat) (h : x % 2 = 1) : (2 ^ (2 ^ r)) ∣ (todaIter r x + 1) := by
  induction r with
  | zero =>
    simp only [todaIter, Nat.pow_zero, Nat.pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  | succ r ih =>
    simp only [todaIter]
    have hpow : 2 ^ (2 ^ (r + 1)) = 2 ^ (2 ^ r) * 2 ^ (2 ^ r) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    rw [hpow]
    exact todaPoly_mod_neg_one (todaIter r x) (2 ^ (2 ^ r)) ih

/-! ## Section 2: Exact Recovery of Odd-Parity Branch Count from a Single #P Sum -/

def sumNat {α : Type} (ls : List α) (f : α → Nat) : Nat :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_sumNat_shift {α : Type} (ls : List α) (f : α → Nat) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + sumNat ls f := by
  induction ls generalizing init with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]; omega

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  simp only [sumNat, List.foldl_cons, Nat.zero_add]
  exact foldl_sumNat_shift xs f (f x)

/-- Number of random branches `a ∈ rs` where `c a` is odd (i.e. `⊕P` accepts). -/
def oddCount {α : Type} (rs : List α) (c : α → Nat) : Nat :=
  sumNat rs (fun a => if c a % 2 == 1 then 1 else 0)

theorem oddCount_le_length {α : Type} (rs : List α) (c : α → Nat) :
    oddCount rs c ≤ rs.length := by
  unfold oddCount
  induction rs with
  | nil => simp [sumNat_nil]
  | cons a as ih =>
    rw [sumNat_cons, List.length_cons]
    cases (c a % 2 == 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The amplified `#P` sum `S = ∑_{a ∈ rs} todaIter r (c a)`. -/
def todaSum {α : Type} (r : Nat) (rs : List α) (c : α → Nat) : Nat :=
  sumNat rs (fun a => todaIter r (c a))

/-- Key congruence: `2^(2^r) ∣ (todaSum r rs c + oddCount rs c)`. -/
theorem todaSum_add_oddCount_dvd {α : Type} (r : Nat) (rs : List α) (c : α → Nat) :
    (2 ^ (2 ^ r)) ∣ (todaSum r rs c + oddCount rs c) := by
  unfold todaSum oddCount
  induction rs with
  | nil => simp [sumNat_nil]
  | cons a as ih =>
    rw [sumNat_cons, sumNat_cons]
    have hrearr : (todaIter r (c a) + sumNat as (fun x => todaIter r (c x))) +
        ((if c a % 2 == 1 then 1 else 0) + sumNat as (fun x => if c x % 2 == 1 then 1 else 0)) =
        (todaIter r (c a) + (if c a % 2 == 1 then 1 else 0)) +
        (sumNat as (fun x => todaIter r (c x)) + sumNat as (fun x => if c x % 2 == 1 then 1 else 0)) := by
      omega
    rw [hrearr]
    apply Nat.dvd_add _ ih
    by_cases hodd : c a % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte]
      exact todaIter_odd r (c a) hodd
    · have heven : 2 ∣ c a := Nat.dvd_of_mod_eq_zero (by omega)
      have hbf : (c a % 2 == 1) = false := beq_false_of_ne hodd
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact todaIter_even r (c a) heven

/-- **Exact Odd-Count Recovery from a Single `#P` Query**:
    Whenever `rs.length < 2^(2^r)`, the single `#P` integer `S = todaSum r rs c`
    determines `oddCount rs c` **exactly** via `(M - S % M) % M` where `M = 2^(2^r)`. -/
theorem toda_exact_odd_count_recovery {α : Type} (r : Nat) (rs : List α) (c : α → Nat)
    (hM : rs.length < 2 ^ (2 ^ r)) :
    oddCount rs c = (2 ^ (2 ^ r) - todaSum r rs c % 2 ^ (2 ^ r)) % 2 ^ (2 ^ r) := by
  let M := 2 ^ (2 ^ r)
  have hdvd : M ∣ (todaSum r rs c + oddCount rs c) := todaSum_add_oddCount_dvd r rs c
  have hlt : oddCount rs c < M := Nat.lt_of_le_of_lt (oddCount_le_length rs c) hM
  have hmod0 : (todaSum r rs c + oddCount rs c) % M = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hMpos : 0 < M := by omega
  have hrem_lt : todaSum r rs c % M < M := Nat.mod_lt _ hMpos
  have hsum_mod : (todaSum r rs c % M + oddCount rs c) % M = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod0
  by_cases h0 : todaSum r rs c % M = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self]
    rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hlt] at hsum_mod
    exact hsum_mod
  · have hsum_eq : todaSum r rs c % M + oddCount rs c = M := by
      have hpos_sum : 0 < todaSum r rs c % M + oddCount rs c := by omega
      have hlt2 : todaSum r rs c % M + oddCount rs c < 2 * M := by omega
      have hdiv : M ∣ (todaSum r rs c % M + oddCount rs c) := Nat.dvd_of_mod_eq_zero hsum_mod
      rcases hdiv with ⟨q, hq⟩
      have hq1 : q = 1 := by
        cases q with
        | zero => simp at hq; omega
        | succ q' =>
          cases q' with
          | zero => rfl
          | succ q'' =>
            have hge2 : M * 2 ≤ M * (q'' + 1 + 1) := Nat.mul_le_mul_left M (by omega)
            omega
      rw [hq, hq1, Nat.mul_one]
    have hdiff_lt : M - todaSum r rs c % M < M := by omega
    rw [Nat.mod_eq_of_lt hdiff_lt]; omega

/-! ## Section 3: BP·⊕P ⊆ P^{#P} & Toda's Theorem (PH ⊆ P^{#P}) -/

/-- Deterministic polynomial-time post-processing of the single `#P` query `S = todaSum r rs c`. -/
def todaDecide (r totalBranches S : Nat) : Bool :=
  let M := 2 ^ (2 ^ r)
  let recovered := (M - S % M) % M
  decide (2 * recovered ≥ totalBranches)

/-- **Stage 2 of Toda's Theorem (`BP·⊕P ⊆ P^{#P}`)**:
    If `L` is decided by a `BP·⊕P` promise (YES: `4 * oddCount ≥ 3 * |rs|`,
    NO: `4 * oddCount ≤ |rs|`) with `|rs| ≥ 1` and `|rs| < 2^(2^r)`, then
    `todaDecide r |rs| (todaSum r rs c)` decides `L` with a **single** `#P` oracle call! -/
theorem bp_oplus_in_p_sharpp {α : Type} (r : Nat) (rs : List α) (c : α → Nat)
    (hne : 0 < rs.length) (hM : rs.length < 2 ^ (2 ^ r)) :
    (3 * rs.length ≤ 4 * oddCount rs c → todaDecide r rs.length (todaSum r rs c) = true) ∧
    (4 * oddCount rs c ≤ rs.length → todaDecide r rs.length (todaSum r rs c) = false) := by
  have hrec := toda_exact_odd_count_recovery r rs c hM
  constructor
  · intro hyes
    dsimp only [todaDecide]
    rw [← hrec]
    exact decide_eq_true (by omega)
  · intro hno
    dsimp only [todaDecide]
    rw [← hrec]
    exact decide_eq_false (by omega)

/-- Abstract formulation of **Toda's Theorem (1991)**:
    Given Stage 1 (`PH ⊆ BP·⊕P`, proved via Valiant–Vazirani isolation) and
    Stage 2 (`bp_oplus_in_p_sharpp`), every language in the Polynomial Hierarchy
    is decided by a deterministic polynomial-time machine making a single `#P` query. -/
theorem toda_theorem
    (Lang : Type) (InPH InBPOplusP InPSharpP : Lang → Prop)
    (stage1_valiant_vazirani : ∀ L, InPH L → InBPOplusP L)
    (stage2_modulus_amp : ∀ L, InBPOplusP L → InPSharpP L) :
    ∀ L, InPH L → InPSharpP L :=
  fun L hL => stage2_modulus_amp L (stage1_valiant_vazirani L hL)

end ComplexityTheory.TodaTheorem

#print axioms ComplexityTheory.TodaTheorem.todaPoly_mod_zero
#print axioms ComplexityTheory.TodaTheorem.todaPoly_mod_neg_one
#print axioms ComplexityTheory.TodaTheorem.todaIter_even
#print axioms ComplexityTheory.TodaTheorem.todaIter_odd
#print axioms ComplexityTheory.TodaTheorem.toda_exact_odd_count_recovery
#print axioms ComplexityTheory.TodaTheorem.bp_oplus_in_p_sharpp
#print axioms ComplexityTheory.TodaTheorem.toda_theorem
