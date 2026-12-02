/-!
# Adleman's Theorem ($\mathbf{BPP} \subseteq \mathbf{P/poly}$)

Author of the original theorem:
  - Leonard M. Adleman (1978), "Two Theorems on Random Polynomial Time",
    FOCS 1978, 75–83 (2002 Turing Award).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1978, Leonard Adleman proved that every language in $\mathbf{BPP}$ (bounded-error
probabilistic polynomial time) can be decided deterministically in polynomial time
with a polynomial-length non-uniform advice string $a_n$ (equivalently, polynomial-size
Boolean circuits): $\mathbf{BPP} \subseteq \mathbf{P/poly}$.

We formalize Adleman's complete proof completely in exact `Nat` arithmetic (zero
floating-point, zero real analysis):

1. **Exact Integer Moment-Generating Identity (`sum_weight_allTuples`)**:
   For a randomized decider `M : X → R → Bool` over a finite coin space `R_dom` of size `m`,
   let `errCount x` be the number of coins `r ∈ R_dom` where `M x r ≠ L x`.
   Over all `t`-tuples `T ∈ allTuples R_dom t`, define the integer weight `2 ^ (tupleErrs M L x T)`.
   We prove the exact identity:
   $$\sum_{T \in R^t} 2^{\mathrm{errs}(T)} = (m + \mathrm{errCount}(x))^t.$$

2. **Pure-`Nat` Chernoff Majority Amplification (`adleman_chernoff_bound`)**:
   With `t = 2 * k` trials, taking the majority vote (`majVote M x T`) errs only when
   `tupleErrs M L x T ≥ k`, in which case `2 ^ k ≤ 2 ^ (tupleErrs M L x T)`.
   Whenever `4 * errCount x ≤ m` (error probability `≤ 1/4`), we prove:
   $$\mathrm{badTuples}(x) \cdot 32^k \le 25^k \cdot m^{2k}.$$

3. **Adleman's Universal Good Advice String (`adleman_universal_advice`, `adlemans_theorem`)**:
   Since `2 * 25^3 = 31250 < 32768 = 32^3`, setting `k = 3 * n + 1` (so `t = 6 * n + 2`
   independent repetitions) gives `2^n * 25^k < 32^k`!
   Summing bad tuples over ALL `2^n` inputs `x ∈ {0, 1}^n` yields total bad tuples
   strictly less than `m^(6n + 2) = |R^(6n + 2)|`. By Pigeonhole, there **exists a single
   fixed advice tuple** `r* ∈ R^(6n + 2)` such that `majVote M x r* = L x` for **EVERY**
   input `x ∈ {0, 1}^n` with ZERO error — proving $\mathbf{BPP} \subseteq \mathbf{P/poly}$!
-/

namespace ComplexityTheory.AdlemanBPP

/-! ## Section 1: Exact `Nat` Sums, Tuples & Moment-Generating Identity -/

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

theorem sumNat_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumNat (xs ++ ys) f = sumNat xs f + sumNat ys f := by
  induction xs with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [List.cons_append, sumNat_cons, sumNat_cons, ih]; omega

theorem sumNat_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    sumNat (xs.map g) f = sumNat xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, sumNat_cons, sumNat_cons, ih]

theorem sumNat_mul_left {α : Type} (ls : List α) (c : Nat) (f : α → Nat) :
    sumNat ls (fun x => c * f x) = c * sumNat ls f := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.mul_add]

theorem sumNat_le {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x ≤ g x) :
    sumNat ls f ≤ sumNat ls g := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumNat_const {α : Type} (ls : List α) (c : Nat) :
    sumNat ls (fun _ => c) = ls.length * c := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons _ xs ih => rw [sumNat_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- All `t`-tuples drawn from `R_dom`. -/
def allTuples {R : Type} (R_dom : List R) : Nat → List (List R)
  | 0 => [[]]
  | t + 1 => R_dom.flatMap (fun r => (allTuples R_dom t).map (r :: ·))

theorem allTuples_length {R : Type} (R_dom : List R) (t : Nat) :
    (allTuples R_dom t).length = R_dom.length ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [allTuples, Nat.pow_succ]
    have hflat : ∀ (L : List R),
        (L.flatMap (fun r => (allTuples R_dom t).map (r :: ·))).length = L.length * R_dom.length ^ t := by
      intro L
      induction L with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
                   ih, ihr, Nat.add_mul, Nat.one_mul]
        omega
    rw [hflat R_dom, Nat.mul_comm]

/-- Number of errors of `M x` on tuple `T` relative to target bit `b`. -/
def tupleErrs {X R : Type} (M : X → R → Bool) (x : X) (b : Bool) : List R → Nat
  | [] => 0
  | r :: rs => (if M x r != b then 1 else 0) + tupleErrs M x b rs

/-- Exact `Nat` moment-generating identity:
    `∑_{T ∈ R^t} 2^(tupleErrs M x b T) = (|R| + errCount)^t`. -/
theorem sum_weight_allTuples {X R : Type} (R_dom : List R) (M : X → R → Bool)
    (x : X) (b : Bool) (t : Nat) :
    sumNat (allTuples R_dom t) (fun T => 2 ^ tupleErrs M x b T) =
      (R_dom.length + (R_dom.filter (fun r => M x r != b)).length) ^ t := by
  induction t with
  | zero =>
    simp [allTuples, sumNat_cons, sumNat_nil, tupleErrs]
  | succ t ih =>
    simp only [allTuples, Nat.pow_succ]
    have hflat : ∀ (L : List R),
        sumNat (L.flatMap (fun r => (allTuples R_dom t).map (r :: ·)))
          (fun T => 2 ^ tupleErrs M x b T) =
        (L.length + (L.filter (fun r => M x r != b)).length) *
          sumNat (allTuples R_dom t) (fun T => 2 ^ tupleErrs M x b T) := by
      intro L
      induction L with
      | nil => simp [sumNat_nil]
      | cons r rs ihr =>
        rw [List.flatMap_cons, sumNat_append, sumNat_map, ihr, List.length_cons, List.filter_cons]
        have hstep : sumNat (allTuples R_dom t) (fun T => 2 ^ tupleErrs M x b (r :: T)) =
            (if M x r != b then 2 else 1) * sumNat (allTuples R_dom t) (fun T => 2 ^ tupleErrs M x b T) := by
          rw [← sumNat_mul_left]
          apply sumNat_congr
          intro T _
          simp only [tupleErrs]
          cases M x r != b
          · simp
          · simp only [↓reduceIte]; rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
        rw [hstep]
        cases M x r != b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        · have : (rs.length + 1 + (rs.filter (fun r => M x r != b)).length) =
              1 + (rs.length + (rs.filter (fun r => M x r != b)).length) := by omega
          rw [this, ← Nat.add_mul]
        · have : (rs.length + 1 + ((rs.filter (fun r => M x r != b)).length + 1)) =
              2 + (rs.length + (rs.filter (fun r => M x r != b)).length) := by omega
          rw [this, ← Nat.add_mul]
    rw [hflat R_dom, ih, Nat.mul_comm]
where
  sumNat_congr {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ a ∈ ls, f a = g a) :
      sumNat ls f = sumNat ls g := by
    induction ls with
    | nil => rfl
    | cons a as ih =>
      rw [sumNat_cons, sumNat_cons, h a (List.mem_cons_self ..),
          ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-! ## Section 2: Majority Amplification & Exact Chernoff Bound -/

/-- Majority vote of `M x` across a tuple `T` of coins: `true` iff at least half output `true`. -/
def majVote {X R : Type} (M : X → R → Bool) (x : X) (T : List R) : Bool :=
  decide (T.length ≤ 2 * (T.filter (fun r => M x r)).length)

/-- Whenever `majVote M x T ≠ b` on a tuple of length `2 * k`, at least `k` coordinates erred! -/
theorem majVote_err_implies_half_errs {X R : Type} (M : X → R → Bool) (x : X) (b : Bool)
    (T : List R) (k : Nat) (hlen : T.length = 2 * k) (herr : majVote M x T ≠ b) :
    k ≤ tupleErrs M x b T := by
  have hpart : ∀ (L : List R),
      (L.filter (fun r => M x r)).length + (L.filter (fun r => !(M x r))).length = L.length := by
    intro L; induction L with
    | nil => simp
    | cons r rs ih => rw [List.filter_cons, List.filter_cons, List.length_cons]; cases M x r <;> simp <;> omega
  have herr_true : ∀ (L : List R), tupleErrs M x true L = (L.filter (fun r => !(M x r))).length := by
    intro L; induction L with
    | nil => rfl
    | cons r rs ih => simp only [tupleErrs, List.filter_cons, ih]; cases M x r <;> simp <;> omega
  have herr_false : ∀ (L : List R), tupleErrs M x false L = (L.filter (fun r => M x r)).length := by
    intro L; induction L with
    | nil => rfl
    | cons r rs ih => simp only [tupleErrs, List.filter_cons, ih]; cases M x r <;> simp <;> omega
  unfold majVote at herr
  have hp := hpart T
  cases b with
  | true =>
    have hfl : decide (T.length ≤ 2 * (T.filter (fun r => M x r)).length) = false := by
      cases h : decide (T.length ≤ 2 * (T.filter (fun r => M x r)).length)
      · rfl
      · exact absurd h herr
    have hlt : ¬ (T.length ≤ 2 * (T.filter (fun r => M x r)).length) := of_decide_eq_false hfl
    rw [herr_true]; omega
  | false =>
    have htr : decide (T.length ≤ 2 * (T.filter (fun r => M x r)).length) = true := by
      cases h : decide (T.length ≤ 2 * (T.filter (fun r => M x r)).length)
      · exact absurd h herr
      · rfl
    have hge : T.length ≤ 2 * (T.filter (fun r => M x r)).length := of_decide_eq_true htr
    rw [herr_false]; omega

theorem mem_allTuples_len {R : Type} (R_dom : List R) :
    ∀ t (T : List R), T ∈ allTuples R_dom t → T.length = t := by
  intro t
  induction t with
  | zero => intro T hT; simp only [allTuples, List.mem_singleton] at hT; subst hT; rfl
  | succ t ih =>
    intro T hT
    rcases List.mem_flatMap.mp hT with ⟨r, _, hmap⟩
    rcases List.mem_map.mp hmap with ⟨T', hT', rfl⟩
    simp [ih T' hT']

/-- **Adleman's Pure-`Nat` Chernoff Majority Bound (`adleman_chernoff_bound`)**:
    If `4 * errCount x ≤ |R_dom|` (error `≤ 1/4`), then over `2 * k` independent trials:
    `badTuples(x) * 32^k ≤ 25^k * |R_dom|^(2 * k)`. -/
theorem adleman_chernoff_bound {X R : Type} (R_dom : List R) (M : X → R → Bool)
    (x : X) (b : Bool) (k : Nat)
    (h14 : 4 * (R_dom.filter (fun r => M x r != b)).length ≤ R_dom.length) :
    ((allTuples R_dom (2 * k)).filter (fun T => majVote M x T != b)).length * 32 ^ k ≤
      25 ^ k * R_dom.length ^ (2 * k) := by
  have hmgf := sum_weight_allTuples R_dom M x b (2 * k)
  -- Lower bound `sumNat ≥ badTuples * 2^k`
  have hpt : ∀ T ∈ allTuples R_dom (2 * k),
      (if majVote M x T != b then 2 ^ k else 0) ≤ 2 ^ tupleErrs M x b T := by
    intro T hT
    cases h : (majVote M x T != b)
    · simp
    · simp only [↓reduceIte]
      have hne : majVote M x T ≠ b := by cases hm : majVote M x T <;> cases b <;> simp_all
      have hlen := mem_allTuples_len R_dom (2 * k) T hT
      exact Nat.pow_le_pow_right (by omega) (majVote_err_implies_half_errs M x b T k hlen hne)
  have hsum := sumNat_le (allTuples R_dom (2 * k)) _ _ hpt
  have hL : sumNat (allTuples R_dom (2 * k)) (fun T => if majVote M x T != b then 2 ^ k else 0) =
      ((allTuples R_dom (2 * k)).filter (fun T => majVote M x T != b)).length * 2 ^ k := by
    have hgen : ∀ (L : List (List R)) (p : List R → Bool) (c : Nat),
        sumNat L (fun T => if p T then c else 0) = (L.filter p).length * c := by
      intro L p c; induction L with
      | nil => simp [sumNat_nil]
      | cons y ys ih => rw [sumNat_cons, List.filter_cons]; cases p y <;> simp [ih, Nat.add_mul, Nat.add_comm]
    exact hgen (allTuples R_dom (2 * k)) (fun T => majVote M x T != b) (2 ^ k)
  rw [hL, hmgf] at hsum
  -- Multiply by `16^k = 4^(2k)`: `bad * 2^k * 16^k = bad * 32^k ≤ (4*(m + e))^(2k) ≤ (5*m)^(2k) = 25^k * m^(2k)`!
  have h4me : 4 * (R_dom.length + (R_dom.filter (fun r => M x r != b)).length) ≤ 5 * R_dom.length := by omega
  have hpow1 : (4 * (R_dom.length + (R_dom.filter (fun r => M x r != b)).length)) ^ (2 * k) ≤
      (5 * R_dom.length) ^ (2 * k) := Nat.pow_le_pow_left h4me (2 * k)
  have hmul : ((allTuples R_dom (2 * k)).filter (fun T => majVote M x T != b)).length * 2 ^ k * 4 ^ (2 * k) ≤
      (R_dom.length + (R_dom.filter (fun r => M x r != b)).length) ^ (2 * k) * 4 ^ (2 * k) :=
    Nat.mul_le_mul_right (4 ^ (2 * k)) hsum
  have h4eq : 4 ^ (2 * k) = 16 ^ k := by rw [Nat.pow_mul]
  have h5eq : 5 ^ (2 * k) = 25 ^ k := by rw [Nat.pow_mul]
  have h32 : 2 ^ k * 16 ^ k = 32 ^ k := by rw [← Nat.mul_pow]
  have hL2 : ((allTuples R_dom (2 * k)).filter (fun T => majVote M x T != b)).length * 32 ^ k =
      ((allTuples R_dom (2 * k)).filter (fun T => majVote M x T != b)).length * 2 ^ k * 4 ^ (2 * k) := by
    rw [h4eq, Nat.mul_assoc, h32]
  have hM2 : (R_dom.length + (R_dom.filter (fun r => M x r != b)).length) ^ (2 * k) * 4 ^ (2 * k) =
      (4 * (R_dom.length + (R_dom.filter (fun r => M x r != b)).length)) ^ (2 * k) := by
    rw [Nat.mul_comm, ← Nat.mul_pow]
  have hR2 : (5 * R_dom.length) ^ (2 * k) = 25 ^ k * R_dom.length ^ (2 * k) := by
    rw [Nat.mul_pow, h5eq]
  rw [hL2, ← hR2]
  exact Nat.le_trans hmul (hM2 ▸ hpow1)

/-! ## Section 3: Adleman's Theorem (`BPP ⊆ P/poly`) -/

/-- Key pure-`Nat` inequality: `2^n * 25^(3*n + 1) < 32^(3*n + 1)` (since `2 * 25^3 = 31250 < 32768 = 32^3`). -/
theorem adleman_arith (n : Nat) : 2 ^ n * 25 ^ (3 * n + 1) < 32 ^ (3 * n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 3 * (n + 1) + 1 = (3 * n + 1) + 3 := by omega
    rw [h1, Nat.pow_succ 2 n, Nat.pow_add 25, Nat.pow_add 32]
    have h3 : 2 * 25 ^ 3 < 32 ^ 3 := by decide
    have hpos : 0 < 2 ^ n * 25 ^ (3 * n + 1) := Nat.mul_pos (Nat.two_pow_pos n) (Nat.pow_pos (by decide))
    calc 2 ^ n * 2 * (25 ^ (3 * n + 1) * 25 ^ 3)
        = (2 ^ n * 25 ^ (3 * n + 1)) * (2 * 25 ^ 3) := by ac_rfl
      _ < 32 ^ (3 * n + 1) * (2 * 25 ^ 3) := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ 32 ^ (3 * n + 1) * 32 ^ 3 := Nat.mul_le_mul_left _ (Nat.le_of_lt h3)

/-- **Adleman's Theorem (`adlemans_theorem`)**:
    For ANY finite input domain `inputs` of size `≤ 2^n`, ANY nonempty coin space `R_dom`,
    and ANY `BPP` machine `M` computing `L` with error `≤ 1/4` on every `x ∈ inputs`,
    there **exists a single fixed advice tuple** `r* ∈ allTuples R_dom (6 * n + 2)` such that
    the deterministic majority circuit `x ↦ majVote M x r*` computes `L(x)` with **ZERO error**
    on EVERY `x ∈ inputs`! -/
theorem adlemans_theorem {X R : Type} (n : Nat) (inputs : List X) (R_dom : List R)
    (M : X → R → Bool) (L : X → Bool)
    (hin : inputs.length ≤ 2 ^ n)
    (hRpos : 0 < R_dom.length)
    (hbpp : ∀ x ∈ inputs, 4 * (R_dom.filter (fun r => M x r != L x)).length ≤ R_dom.length) :
    ∃ r_star ∈ allTuples R_dom (2 * (3 * n + 1)),
      ∀ x ∈ inputs, majVote M x r_star = L x := by
  let k := 3 * n + 1
  let tuples := allTuples R_dom (2 * k)
  -- Suppose for contradiction that EVERY `T ∈ tuples` fails on at least one `x ∈ inputs`!
  apply Classical.byContradiction
  intro hno
  have hall_bad : ∀ T ∈ tuples, ∃ x ∈ inputs, majVote M x T != L x := by
    intro T hT
    apply Classical.byContradiction
    intro hgood
    apply hno
    refine ⟨T, hT, fun x hx => ?_⟩
    cases hm : majVote M x T <;> cases hl : L x
    · rfl
    · exfalso; apply hgood; exact ⟨x, hx, by simp [hm, hl]⟩
    · exfalso; apply hgood; exact ⟨x, hx, by simp [hm, hl]⟩
    · rfl
  -- Double counting: `|tuples| ≤ ∑_{x ∈ inputs} badTuples(x)`
  have hcover : ∀ (L_t : List (List R)), (∀ T ∈ L_t, ∃ x ∈ inputs, majVote M x T != L x) →
      L_t.length ≤ sumNat inputs (fun x => (L_t.filter (fun T => majVote M x T != L x)).length) := by
    intro L_t
    induction L_t with
    | nil => intro _; simp
    | cons T Ts ih =>
      intro hcov
      obtain ⟨x₀, hx₀, hbad₀⟩ := hcov T (List.mem_cons_self ..)
      have hrec := ih (fun U hU => hcov U (List.mem_cons_of_mem _ hU))
      have hstep : ∀ (xs : List X), x₀ ∈ xs →
          sumNat xs (fun x => (Ts.filter (fun U => majVote M x U != L x)).length) + 1 ≤
          sumNat xs (fun x => ((T :: Ts).filter (fun U => majVote M x U != L x)).length) := by
        intro xs
        induction xs with
        | nil => intro h; cases h
        | cons y ys ihy =>
          intro hmem
          rw [sumNat_cons, sumNat_cons]
          have hle_tail : sumNat ys (fun x => (Ts.filter (fun U => majVote M x U != L x)).length) ≤
              sumNat ys (fun x => ((T :: Ts).filter (fun U => majVote M x U != L x)).length) := by
            apply sumNat_le ys; intro z _; rw [List.filter_cons]; cases majVote M z T != L z <;> simp
          rcases List.mem_cons.mp hmem with rfl | hm
          · rw [List.filter_cons, hbad₀]; simp only [↓reduceIte, List.length_cons]; omega
          · have hrec_y := ihy hm
            rw [List.filter_cons]
            cases majVote M y T != L y <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      rw [List.length_cons]
      exact Nat.le_trans (Nat.add_le_add_right hrec 1) (hstep inputs hx₀)
  have hcov_tot := hcover tuples hall_bad
  -- Multiply by `32^k`: `|tuples| * 32^k ≤ ∑_{x ∈ inputs} (badTuples(x) * 32^k) ≤ |inputs| * 25^k * |R|^(2k)`
  have hmul_sum : tuples.length * 32 ^ k ≤
      sumNat inputs (fun x => (tuples.filter (fun T => majVote M x T != L x)).length * 32 ^ k) := by
    have hright : sumNat inputs (fun x => (tuples.filter (fun T => majVote M x T != L x)).length * 32 ^ k) =
        sumNat inputs (fun x => (tuples.filter (fun T => majVote M x T != L x)).length) * 32 ^ k := by
      have hgen : ∀ (xs : List X) (f : X → Nat) (c : Nat),
          sumNat xs (fun x => f x * c) = sumNat xs f * c := by
        intro xs f c; induction xs with
        | nil => simp [sumNat_nil]
        | cons y ys ihy => rw [sumNat_cons, sumNat_cons, ihy, Nat.add_mul]
      exact hgen inputs _ _
    rw [hright]; exact Nat.mul_le_mul_right (32 ^ k) hcov_tot
  have hbound : sumNat inputs (fun x => (tuples.filter (fun T => majVote M x T != L x)).length * 32 ^ k) ≤
      inputs.length * (25 ^ k * R_dom.length ^ (2 * k)) := by
    calc sumNat inputs (fun x => (tuples.filter (fun T => majVote M x T != L x)).length * 32 ^ k)
        ≤ sumNat inputs (fun _ => 25 ^ k * R_dom.length ^ (2 * k)) :=
          sumNat_le inputs _ _ (fun x hx => adleman_chernoff_bound R_dom M x (L x) k (hbpp x hx))
      _ = inputs.length * (25 ^ k * R_dom.length ^ (2 * k)) := sumNat_const inputs _
  have hcomb : R_dom.length ^ (2 * k) * 32 ^ k ≤ 2 ^ n * 25 ^ k * R_dom.length ^ (2 * k) := by
    have htlen : tuples.length = R_dom.length ^ (2 * k) := allTuples_length R_dom (2 * k)
    calc R_dom.length ^ (2 * k) * 32 ^ k
        = tuples.length * 32 ^ k := by rw [htlen]
      _ ≤ inputs.length * (25 ^ k * R_dom.length ^ (2 * k)) := Nat.le_trans hmul_sum hbound
      _ ≤ 2 ^ n * (25 ^ k * R_dom.length ^ (2 * k)) := Nat.mul_le_mul_right _ hin
      _ = 2 ^ n * 25 ^ k * R_dom.length ^ (2 * k) := by ac_rfl
  have hRpow_pos : 0 < R_dom.length ^ (2 * k) := Nat.pow_pos hRpos
  have hle_cancel : 32 ^ k ≤ 2 ^ n * 25 ^ k := by
    have hrearr : 32 ^ k * R_dom.length ^ (2 * k) ≤ (2 ^ n * 25 ^ k) * R_dom.length ^ (2 * k) := by
      rwa [Nat.mul_comm (32 ^ k)]
    exact Nat.le_of_mul_le_mul_right hrearr hRpow_pos
  have hlt : 2 ^ n * 25 ^ k < 32 ^ k := adleman_arith n
  exact absurd hle_cancel (Nat.not_le_of_gt hlt)

end ComplexityTheory.AdlemanBPP

#print axioms ComplexityTheory.AdlemanBPP.sum_weight_allTuples
#print axioms ComplexityTheory.AdlemanBPP.adleman_chernoff_bound
#print axioms ComplexityTheory.AdlemanBPP.adleman_arith
#print axioms ComplexityTheory.AdlemanBPP.adlemans_theorem
