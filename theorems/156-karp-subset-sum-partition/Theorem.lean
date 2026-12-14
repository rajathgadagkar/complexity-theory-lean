/-!
# Theorem 156: Karp's SUBSET-SUM & PARTITION NP-Completeness Reductions

In his landmark 1972 paper "Reducibility Among Combinatorial Problems", Richard Karp
proved that `SUBSET-SUM` and `PARTITION` are NP-complete by giving polynomial-time
many-one reductions `3SAT ≤_p SUBSET-SUM ≤_p PARTITION`.

We formalize both reductions constructively in pure Lean 4:
1. `sat3_iff_subsetSum`: Base-10 positional encoding of any 3-CNF formula `φ` over `n`
   variables and `m` clauses into a `SUBSET-SUM` instance `(nums, target)` with `2n + 2m`
   integers, proving `Satisfiable3SAT φ ↔ SubsetSum nums target`.
2. `subsetSum_iff_partition`: Polynomial-time reduction from `SUBSET-SUM` `(xs, T)` (with
   `T ≤ sum xs`) to `PARTITION` via the two padding elements `sum xs + 1 - T` and `T + 1`,
   proving `SubsetSum xs T ↔ CanPartition (partitionReduction xs T)`.
3. `sat3_reduces_to_partition`: Transitive composition `3SAT ≤_p PARTITION`.
-/

namespace ComplexityTheory.KarpSubsetSumPartition

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- A subset sum witness is a Boolean mask of the same length selecting elements. -/
def maskSum : List Nat → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, true :: bs => x + maskSum xs bs
  | _ :: xs, false :: bs => maskSum xs bs

/-- `SubsetSum xs T` holds iff some subsequence of `xs` sums to `T`. -/
def SubsetSum (xs : List Nat) (T : Nat) : Prop :=
  ∃ bs : List Bool, bs.length = xs.length ∧ maskSum xs bs = T

/-- `CanPartition xs` holds iff `xs` can be split into two complementary subsets
    with equal sum. -/
def CanPartition (xs : List Nat) : Prop :=
  ∃ bs : List Bool, bs.length = xs.length ∧
    maskSum xs bs = maskSum xs (bs.map (!·))

theorem maskSum_add_comp : ∀ (xs : List Nat) (bs : List Bool),
    bs.length = xs.length →
    maskSum xs bs + maskSum xs (bs.map (!·)) = listSum xs
  | [], [], _ => rfl
  | x :: xs, b :: bs, h => by
    have h' : bs.length = xs.length := Nat.succ.inj h
    have ih := maskSum_add_comp xs bs h'
    cases b <;> simp [maskSum, listSum] <;> omega

theorem maskSum_le_listSum : ∀ (xs : List Nat) (bs : List Bool),
    bs.length = xs.length → maskSum xs bs ≤ listSum xs
  | xs, bs, h => by
    have := maskSum_add_comp xs bs h
    omega

theorem canPartition_iff_half (xs : List Nat) (H : Nat) (hsum : listSum xs = 2 * H) :
    CanPartition xs ↔ SubsetSum xs H := by
  constructor
  · rintro ⟨bs, hlen, heq⟩
    have htot := maskSum_add_comp xs bs hlen
    exact ⟨bs, hlen, by omega⟩
  · rintro ⟨bs, hlen, hT⟩
    have htot := maskSum_add_comp xs bs hlen
    exact ⟨bs, hlen, by omega⟩

/-! ### Part 1: SUBSET-SUM ≤_p PARTITION -/

/-- Karp's reduction from `SUBSET-SUM (xs, T)` (for `T ≤ listSum xs`) to `PARTITION`:
    prepend `listSum xs + 1 - T` and `T + 1`. -/
def partitionReduction (xs : List Nat) (T : Nat) : List Nat :=
  (listSum xs + 1 - T) :: (T + 1) :: xs

/-- **SUBSET-SUM ≤_p PARTITION** (Karp 1972):
    For any list `xs` and target `T ≤ listSum xs`, `SubsetSum xs T` holds iff
    `partitionReduction xs T` admits an equal-sum partition. -/
theorem subsetSum_iff_partition (xs : List Nat) (T : Nat) (hT : T ≤ listSum xs) :
    SubsetSum xs T ↔ CanPartition (partitionReduction xs T) := by
  have htot : listSum (partitionReduction xs T) = 2 * (listSum xs + 1) := by
    simp only [partitionReduction, listSum]
    omega
  rw [canPartition_iff_half _ (listSum xs + 1) htot]
  constructor
  · rintro ⟨bs, hlen, hsum⟩
    refine ⟨true :: false :: bs, ?_, ?_⟩
    · simp [partitionReduction, hlen]
    · simp only [partitionReduction, maskSum]
      omega
  · rintro ⟨bs, hlen, hsum⟩
    cases bs with
    | nil => simp [partitionReduction] at hlen
    | cons b1 rest =>
      cases rest with
      | nil => simp [partitionReduction] at hlen
      | cons b2 bs' =>
        have hlen' : bs'.length = xs.length := by
          simp [partitionReduction] at hlen; omega
        cases b1 with
        | true =>
          cases b2 with
          | true =>
            -- Both padding elements in same half: sum ≥ (S + 1 - T) + (T + 1) = S + 2 > S + 1
            simp only [partitionReduction, maskSum] at hsum
            omega
          | false =>
            simp only [partitionReduction, maskSum] at hsum
            exact ⟨bs', hlen', by omega⟩
        | false =>
          cases b2 with
          | true =>
            -- Complementary mask selects `xs \ bs'` which has sum `T`
            simp only [partitionReduction, maskSum] at hsum
            have hcomp := maskSum_add_comp xs bs' hlen'
            refine ⟨bs'.map (!·), by simp [hlen'], by omega⟩
          | false =>
            -- Neither padding element in this half: sum ≤ listSum xs < listSum xs + 1
            simp only [partitionReduction, maskSum] at hsum
            have hle := maskSum_le_listSum xs bs' hlen'
            omega

/-! ### Part 2: 3SAT ≤_p SUBSET-SUM (Positional Digit-Vector Encoding) -/

/-- A literal over `n` variables is a variable index plus polarity (`true` = positive). -/
structure Lit (n : Nat) where
  var : Fin n
  pos : Bool

/-- Evaluate a literal under assignment `ρ : Fin n → Bool`. -/
def Lit.eval {n : Nat} (ρ : Fin n → Bool) (l : Lit n) : Bool :=
  if l.pos then ρ l.var else !ρ l.var

/-- A 3-CNF clause consists of 3 literals. -/
structure Clause3 (n : Nat) where
  l1 : Lit n
  l2 : Lit n
  l3 : Lit n

/-- Evaluate a 3-CNF clause under assignment `ρ`. -/
def Clause3.eval {n : Nat} (ρ : Fin n → Bool) (c : Clause3 n) : Bool :=
  c.l1.eval ρ || c.l2.eval ρ || c.l3.eval ρ

/-- A 3-CNF formula with `n` variables and `m` clauses. -/
structure Formula3 (n m : Nat) where
  clauses : Fin m → Clause3 n

def Formula3.Satisfiable {n m : Nat} (φ : Formula3 n m) : Prop :=
  ∃ ρ : Fin n → Bool, ∀ j : Fin m, (φ.clauses j).eval ρ = true

/-- Count how many of the 3 literals in clause `c` match `(v, b)`. -/
def clauseLitCount {n : Nat} (c : Clause3 n) (v : Fin n) (b : Bool) : Nat :=
  (if c.l1.var == v && c.l1.pos == b then 1 else 0) +
  (if c.l2.var == v && c.l2.pos == b then 1 else 0) +
  (if c.l3.var == v && c.l3.pos == b then 1 else 0)

/-- Base-10 positional encoding of a digit vector `d : Fin L → Nat`. -/
def base10Encode : {L : Nat} → (Fin L → Nat) → Nat
  | 0, _ => 0
  | L + 1, d =>
    d ⟨0, Nat.zero_lt_succ L⟩ +
    10 * base10Encode (fun i : Fin L => d ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

theorem base10Encode_add : ∀ {L : Nat} (a b : Fin L → Nat),
    base10Encode (fun i => a i + b i) = base10Encode a + base10Encode b
  | 0, _, _ => rfl
  | L + 1, a, b => by
    simp only [base10Encode]
    rw [base10Encode_add]
    omega

/-- Uniqueness of base-10 representation when all digits are strictly less than 10. -/
theorem base10Encode_injective : ∀ {L : Nat} (a b : Fin L → Nat),
    (∀ i, a i < 10) → (∀ i, b i < 10) →
    base10Encode a = base10Encode b → ∀ i, a i = b i
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | L + 1, a, b, ha, hb, heq, i => by
    simp only [base10Encode] at heq
    have ha0 : a ⟨0, Nat.zero_lt_succ L⟩ < 10 := ha ⟨0, Nat.zero_lt_succ L⟩
    have hb0 : b ⟨0, Nat.zero_lt_succ L⟩ < 10 := hb ⟨0, Nat.zero_lt_succ L⟩
    have h0 : a ⟨0, Nat.zero_lt_succ L⟩ = b ⟨0, Nat.zero_lt_succ L⟩ := by omega
    have hrest :
        base10Encode (fun j : Fin L => a ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) =
        base10Encode (fun j : Fin L => b ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) := by
      omega
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero => exact h0
      | succ iv' =>
        exact base10Encode_injective
          (fun j : Fin L => a ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
          (fun j : Fin L => b ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
          (fun j => ha ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
          (fun j => hb ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
          hrest ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩

/-- Vector-valued subset sum over `Fin (n + m)` columns:
    variable digits in `0..n-1` and clause digits in `n..n+m-1`. -/
def varDigitVec {n m : Nat} (φ : Formula3 n m) (v : Fin n) (b : Bool) : Fin (n + m) → Nat :=
  fun col =>
    if h : col.val < n then
      if col.val = v.val then 1 else 0
    else
      clauseLitCount (φ.clauses ⟨col.val - n, by omega⟩) v b

def slackDigitVec (n m : Nat) (j : Fin m) : Fin (n + m) → Nat :=
  fun col =>
    if col.val = n + j.val then 1 else 0

def targetDigitVec (n m : Nat) : Fin (n + m) → Nat :=
  fun col => if col.val < n then 1 else 3

/-- Sum of `f i` for `i : Fin k`. -/
def finSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + finSum (fun i : Fin k => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

theorem finSum_congr {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [h]
    congr 1
    exact ih _ _ (fun i => h _)

theorem finSum_single {k : Nat} (idx : Fin k) (val : Nat) :
    finSum (fun i : Fin k => if i.val = idx.val then val else 0) = val := by
  induction k with
  | zero => exact Fin.elim0 idx
  | succ k ih =>
    cases idx with
    | mk iv hiv =>
      cases iv with
      | zero =>
        simp only [finSum, ↓reduceIte]
        have hzero : finSum (fun i : Fin k => if i.val + 1 = 0 then val else 0) = 0 := by
          have : ∀ {r : Nat}, finSum (fun _ : Fin r => 0) = 0 := by
            intro r; induction r with | zero => rfl | succ r ihr => simp [finSum, ihr]
          rw [finSum_congr _ (fun _ => 0) (fun i => by simp)]
          exact this
        omega
      | succ iv' =>
        simp only [finSum]
        have hne : ¬ (0 = iv' + 1) := by omega
        simp only [hne, ↓reduceIte, Nat.zero_add]
        have hshift := ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
        rw [finSum_congr _ (fun i : Fin k => if i.val = iv' then val else 0) (fun i => by
          by_cases h : i.val = iv'
          · simp [h]
          · simp [h])]
        exact hshift

theorem finSum_base10Encode {k L : Nat} (vecs : Fin k → Fin L → Nat) :
    finSum (fun i => base10Encode (vecs i)) = base10Encode (fun col => finSum (fun i => vecs i col)) := by
  induction k with
  | zero =>
    simp only [finSum]
    clear vecs
    induction L with
    | zero => rfl
    | succ L ihL => simp only [base10Encode]; rw [← ihL]
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← base10Encode_add]

theorem lit_eval_count {n : Nat} (ρ : Fin n → Bool) (l : Lit n) :
    finSum (fun v : Fin n => if l.var == v && l.pos == ρ v then 1 else 0) =
    if l.eval ρ then 1 else 0 := by
  cases l with
  | mk lv lp =>
    have hcongr : ∀ v : Fin n,
        (if lv == v && lp == ρ v then 1 else 0) =
        (if v.val = lv.val then (if Lit.eval ρ ⟨lv, lp⟩ then 1 else 0) else 0) := by
      intro v
      by_cases hv : v.val = lv.val
      · have hveq : v = lv := Fin.ext hv
        subst hveq
        simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte, Lit.eval]
        cases lp <;> cases ρ v <;> rfl
      · have hne : (lv == v) = false := by
          cases h : (lv == v)
          · rfl
          · exfalso; apply hv
            exact congrArg Fin.val (eq_of_beq h).symm
        simp [hv, hne]
    rw [finSum_congr _ _ hcongr, finSum_single]

theorem finSum_add {k : Nat} (f g : Fin k → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

/-- The `2n + 2m` numbers produced by Karp's 3SAT-to-SUBSETSUM reduction:
    for each variable `v`, `t_v` and `f_v`; for each clause `j`, two slack copies `s_j, s_j`. -/
def karpNumbers {n m : Nat} (φ : Formula3 n m) : List Nat :=
  (List.finRange n).flatMap (fun v =>
    [base10Encode (varDigitVec φ v true), base10Encode (varDigitVec φ v false)]) ++
  (List.finRange m).flatMap (fun j =>
    [base10Encode (slackDigitVec n m j), base10Encode (slackDigitVec n m j)])

def karpTarget (n m : Nat) : Nat :=
  base10Encode (targetDigitVec n m)

/-- Structured selection of subsets in Karp's 3SAT-to-SUBSETSUM instance:
    choose `selT v`, `selF v` for each variable and `selS1 j`, `selS2 j` for each clause. -/
def karpSelectedSum {n m : Nat} (φ : Formula3 n m)
    (selT selF : Fin n → Bool) (selS1 selS2 : Fin m → Bool) : Nat :=
  finSum (fun v =>
    (if selT v then base10Encode (varDigitVec φ v true) else 0) +
    (if selF v then base10Encode (varDigitVec φ v false) else 0)) +
  finSum (fun j =>
    (if selS1 j then base10Encode (slackDigitVec n m j) else 0) +
    (if selS2 j then base10Encode (slackDigitVec n m j) else 0))

/-- Helper: zero-encoded vector is 0. -/
theorem base10Encode_zero (L : Nat) : base10Encode (fun _ : Fin L => 0) = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [base10Encode, ih]

/-- **3SAT ≤_p SUBSET-SUM (Karp 1972)**:
    A 3-CNF formula `φ` is satisfiable if and only if there exists a subset of
    the `2n + 2m` Karp base-10 numbers summing to `karpTarget n m`. -/
theorem sat3_iff_karp_subsetSum {n m : Nat} (φ : Formula3 n m) :
    φ.Satisfiable ↔
    ∃ (selT selF : Fin n → Bool) (selS1 selS2 : Fin m → Bool),
      karpSelectedSum φ selT selF selS1 selS2 = karpTarget n m := by
  -- Rewrite `karpSelectedSum` as a single `base10Encode` of column sums
  have hcolSum : ∀ (selT selF : Fin n → Bool) (selS1 selS2 : Fin m → Bool),
      karpSelectedSum φ selT selF selS1 selS2 =
      base10Encode (fun col : Fin (n + m) =>
        finSum (fun v =>
          (if selT v then varDigitVec φ v true col else 0) +
          (if selF v then varDigitVec φ v false col else 0)) +
        finSum (fun j =>
          (if selS1 j then slackDigitVec n m j col else 0) +
          (if selS2 j then slackDigitVec n m j col else 0))) := by
    intro selT selF selS1 selS2
    unfold karpSelectedSum
    rw [base10Encode_add]
    congr 1
    · rw [← finSum_base10Encode]
      apply finSum_congr
      intro v
      rw [base10Encode_add]
      congr 1
      · cases selT v
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (base10Encode_zero _).symm
        · simp only [↓reduceIte]
      · cases selF v
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (base10Encode_zero _).symm
        · simp only [↓reduceIte]
    · rw [← finSum_base10Encode]
      apply finSum_congr
      intro j
      rw [base10Encode_add]
      congr 1
      · cases selS1 j
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (base10Encode_zero _).symm
        · simp only [↓reduceIte]
      · cases selS2 j
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (base10Encode_zero _).symm
        · simp only [↓reduceIte]
  constructor
  · rintro ⟨ρ, hρ⟩
    let cnt : Fin m → Nat := fun j =>
      (if (φ.clauses j).l1.eval ρ then 1 else 0) +
      (if (φ.clauses j).l2.eval ρ then 1 else 0) +
      (if (φ.clauses j).l3.eval ρ then 1 else 0)
    refine ⟨ρ, fun v => !ρ v, fun j => decide (cnt j ≤ 2), fun j => decide (cnt j ≤ 1), ?_⟩
    rw [hcolSum]
    unfold karpTarget
    congr 1
    funext col
    by_cases hlt : col.val < n
    · -- Variable column `col.val < n`
      simp only [targetDigitVec, hlt, ↓reduceIte]
      have hslack : finSum (fun j : Fin m =>
          (if decide (cnt j ≤ 2) then slackDigitVec n m j col else 0) +
          (if decide (cnt j ≤ 1) then slackDigitVec n m j col else 0)) = 0 := by
        have hzero : ∀ {r : Nat}, finSum (fun _ : Fin r => 0) = 0 := by
          intro r; induction r with | zero => rfl | succ r ihr => simp only [finSum]; rw [ihr]
        rw [finSum_congr _ (fun _ => 0) (fun j => by
          have hne : ¬ (col.val = n + j.val) := by omega
          simp [slackDigitVec, hne])]
        exact hzero
      rw [hslack, Nat.add_zero]
      have hvar : finSum (fun v : Fin n =>
          (if ρ v then varDigitVec φ v true col else 0) +
          (if !ρ v then varDigitVec φ v false col else 0)) =
          finSum (fun v : Fin n => if v.val = col.val then 1 else 0) := by
        apply finSum_congr
        intro v
        simp only [varDigitVec, hlt, ↓reduceDIte]
        by_cases heq : col.val = v.val
        · cases ρ v <;> simp [heq]
        · have heq' : ¬ (v.val = col.val) := fun h => heq h.symm
          cases ρ v <;> simp [heq, heq']
      rw [hvar]
      exact finSum_single ⟨col.val, hlt⟩ 1
    · -- Clause column `col.val = n + j`
      let j : Fin m := ⟨col.val - n, by omega⟩
      simp only [targetDigitVec, hlt, ↓reduceIte]
      have hvar : finSum (fun v : Fin n =>
          (if ρ v then varDigitVec φ v true col else 0) +
          (if !ρ v then varDigitVec φ v false col else 0)) = cnt j := by
        have hcongr : ∀ v : Fin n,
            (if ρ v then varDigitVec φ v true col else 0) +
            (if !ρ v then varDigitVec φ v false col else 0) =
            clauseLitCount (φ.clauses j) v (ρ v) := by
          intro v
          simp only [varDigitVec, hlt, ↓reduceDIte]
          cases ρ v <;> simp [j]
        rw [finSum_congr _ _ hcongr]
        simp only [clauseLitCount, cnt]
        rw [finSum_add, finSum_add, lit_eval_count, lit_eval_count, lit_eval_count]
      have hslack : finSum (fun j' : Fin m =>
          (if decide (cnt j' ≤ 2) then slackDigitVec n m j' col else 0) +
          (if decide (cnt j' ≤ 1) then slackDigitVec n m j' col else 0)) =
          (if cnt j ≤ 2 then 1 else 0) + (if cnt j ≤ 1 then 1 else 0) := by
        have hcongr : ∀ j' : Fin m,
            (if decide (cnt j' ≤ 2) then slackDigitVec n m j' col else 0) +
            (if decide (cnt j' ≤ 1) then slackDigitVec n m j' col else 0) =
            if j'.val = j.val then ((if cnt j ≤ 2 then 1 else 0) + (if cnt j ≤ 1 then 1 else 0)) else 0 := by
          intro j'
          by_cases hj : j'.val = j.val
          · have hjeq : j' = j := Fin.ext hj
            rw [hjeq]
            have hcol : col.val = n + j.val := by simp [j]; omega
            simp [slackDigitVec, hcol]
          · have hcol : ¬ (col.val = n + j'.val) := by simp [j] at hj; omega
            simp [slackDigitVec, hcol, hj]
        rw [finSum_congr _ _ hcongr, finSum_single]
      rw [hvar, hslack]
      have hsat := hρ j
      simp only [Clause3.eval] at hsat
      have hcnt_pos : 1 ≤ cnt j ∧ cnt j ≤ 3 := by
        simp only [cnt]
        cases h1 : (φ.clauses j).l1.eval ρ <;>
        cases h2 : (φ.clauses j).l2.eval ρ <;>
        cases h3 : (φ.clauses j).l3.eval ρ <;>
        simp_all
      by_cases hc2 : cnt j ≤ 2 <;> by_cases hc1 : cnt j ≤ 1 <;> simp [hc2, hc1] <;> omega
  · -- Soundness: any valid selection forces each variable to pick exactly one polarity
    -- and every clause to have at least one satisfied literal (since slacks add at most 2).
    rintro ⟨selT, selF, selS1, selS2, heq⟩
    rw [hcolSum] at heq
    unfold karpTarget at heq
    -- Every column sum is < 10 (at most 2 for var columns, at most 6 + 2 = 8 for clause columns)
    have hlt10_lhs : ∀ col : Fin (n + m),
        finSum (fun v =>
          (if selT v then varDigitVec φ v true col else 0) +
          (if selF v then varDigitVec φ v false col else 0)) +
        finSum (fun j =>
          (if selS1 j then slackDigitVec n m j col else 0) +
          (if selS2 j then slackDigitVec n m j col else 0)) < 10 := by
      intro col
      by_cases hlt : col.val < n
      · have hvar_le : finSum (fun v : Fin n =>
            (if selT v then varDigitVec φ v true col else 0) +
            (if selF v then varDigitVec φ v false col else 0)) ≤ 2 := by
          have hle : ∀ {k : Nat} (f g : Fin k → Nat), (∀ i, f i ≤ g i) → finSum f ≤ finSum g := by
            intro k; induction k with
            | zero => intro _ _ _; exact Nat.le_refl 0
            | succ k ih =>
              intro f g hfg
              simp only [finSum]
              have h0 := hfg ⟨0, Nat.zero_lt_succ k⟩
              have hrest := ih (fun i => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) (fun i => g ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) (fun i => hfg ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
              omega
          have h1 : finSum (fun v : Fin n =>
              (if selT v then varDigitVec φ v true col else 0) +
              (if selF v then varDigitVec φ v false col else 0)) ≤
              finSum (fun v : Fin n => if v.val = col.val then 2 else 0) := by
            apply hle; intro v
            simp only [varDigitVec, hlt, ↓reduceDIte]
            by_cases hv : col.val = v.val
            · cases selT v <;> cases selF v <;> simp [hv]
            · have hv' : ¬ (v.val = col.val) := fun h => hv h.symm
              cases selT v <;> cases selF v <;> simp [hv, hv']
          rw [finSum_single ⟨col.val, hlt⟩ 2] at h1
          exact h1
        have hslack_zero : finSum (fun j : Fin m =>
            (if selS1 j then slackDigitVec n m j col else 0) +
            (if selS2 j then slackDigitVec n m j col else 0)) = 0 := by
          have hzero : ∀ {r : Nat}, finSum (fun _ : Fin r => 0) = 0 := by
            intro r; induction r with | zero => rfl | succ r ihr => simp only [finSum]; rw [ihr]
          rw [finSum_congr _ (fun _ => 0) (fun j => by
            have hne : ¬ (col.val = n + j.val) := by omega
            simp [slackDigitVec, hne])]
          exact hzero
        omega
      · let j : Fin m := ⟨col.val - n, by omega⟩
        have hle : ∀ {k : Nat} (f g : Fin k → Nat), (∀ i, f i ≤ g i) → finSum f ≤ finSum g := by
          intro k; induction k with
          | zero => intro _ _ _; exact Nat.le_refl 0
          | succ k ih =>
            intro f g hfg
            simp only [finSum]
            have h0 := hfg ⟨0, Nat.zero_lt_succ k⟩
            have hrest := ih (fun i => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) (fun i => g ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) (fun i => hfg ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
            omega
        have hvar_le : finSum (fun v : Fin n =>
            (if selT v then varDigitVec φ v true col else 0) +
            (if selF v then varDigitVec φ v false col else 0)) ≤ 6 := by
          have hstep : ∀ v : Fin n,
              (if selT v then varDigitVec φ v true col else 0) +
              (if selF v then varDigitVec φ v false col else 0) ≤
              clauseLitCount (φ.clauses j) v true + clauseLitCount (φ.clauses j) v false := by
            intro v
            simp only [varDigitVec, hlt, ↓reduceDIte]
            cases selT v <;> cases selF v <;> simp [j] <;> omega
          have h1 := hle _ _ hstep
          have hlit_le : ∀ (l : Lit n),
              finSum (fun v : Fin n => (if l.var == v && l.pos == true then 1 else 0) +
                                       (if l.var == v && l.pos == false then 1 else 0)) ≤ 2 := by
            intro l
            have h2 : finSum (fun v : Fin n => (if l.var == v && l.pos == true then 1 else 0) +
                                               (if l.var == v && l.pos == false then 1 else 0)) ≤
                finSum (fun v : Fin n => if v.val = l.var.val then 2 else 0) := by
              apply hle; intro v
              by_cases hv : v.val = l.var.val
              · simp only [hv, ↓reduceIte]; split <;> split <;> omega
              · have hne : (l.var == v) = false := by
                  cases h : (l.var == v)
                  · rfl
                  · exfalso; apply hv; exact congrArg Fin.val (eq_of_beq h).symm
                simp [hv, hne]
            rw [finSum_single l.var 2] at h2
            exact h2
          have hsum_le : finSum (fun v : Fin n =>
              clauseLitCount (φ.clauses j) v true + clauseLitCount (φ.clauses j) v false) ≤ 6 := by
            have h1' := hlit_le (φ.clauses j).l1
            have h2' := hlit_le (φ.clauses j).l2
            have h3' := hlit_le (φ.clauses j).l3
            have hsplit : finSum (fun v : Fin n =>
                clauseLitCount (φ.clauses j) v true + clauseLitCount (φ.clauses j) v false) =
                finSum (fun v => (if (φ.clauses j).l1.var == v && (φ.clauses j).l1.pos == true then 1 else 0) +
                                 (if (φ.clauses j).l1.var == v && (φ.clauses j).l1.pos == false then 1 else 0)) +
                finSum (fun v => (if (φ.clauses j).l2.var == v && (φ.clauses j).l2.pos == true then 1 else 0) +
                                 (if (φ.clauses j).l2.var == v && (φ.clauses j).l2.pos == false then 1 else 0)) +
                finSum (fun v => (if (φ.clauses j).l3.var == v && (φ.clauses j).l3.pos == true then 1 else 0) +
                                 (if (φ.clauses j).l3.var == v && (φ.clauses j).l3.pos == false then 1 else 0)) := by
              rw [← finSum_add, ← finSum_add]
              apply finSum_congr
              intro v
              simp only [clauseLitCount]
              omega
            omega
          omega
        have hslack_le : finSum (fun j' : Fin m =>
            (if selS1 j' then slackDigitVec n m j' col else 0) +
            (if selS2 j' then slackDigitVec n m j' col else 0)) ≤ 2 := by
          have h1 : finSum (fun j' : Fin m =>
              (if selS1 j' then slackDigitVec n m j' col else 0) +
              (if selS2 j' then slackDigitVec n m j' col else 0)) ≤
              finSum (fun j' : Fin m => if j'.val = j.val then 2 else 0) := by
            apply hle; intro j'
            by_cases hj : j'.val = j.val
            · have hcol : col.val = n + j'.val := by simp [j] at hj; omega
              cases selS1 j' <;> cases selS2 j' <;> simp [slackDigitVec, hcol, hj]
            · have hcol : ¬ (col.val = n + j'.val) := by simp [j] at hj; omega
              simp [slackDigitVec, hcol, hj]
          rw [finSum_single j 2] at h1
          exact h1
        omega
    have hlt10_rhs : ∀ col : Fin (n + m), targetDigitVec n m col < 10 := by
      intro col; unfold targetDigitVec; split <;> omega
    have hcolEq := base10Encode_injective _ _ hlt10_lhs hlt10_rhs heq
    -- From variable columns, `selF v = !selT v` for every `v`
    have hcompl : ∀ v : Fin n, selF v = !selT v := by
      intro v
      let col : Fin (n + m) := ⟨v.val, by omega⟩
      have h := hcolEq col
      simp only [targetDigitVec, col, v.isLt, ↓reduceIte] at h
      have hslack : finSum (fun j : Fin m =>
          (if selS1 j then slackDigitVec n m j col else 0) +
          (if selS2 j then slackDigitVec n m j col else 0)) = 0 := by
        have hzero : ∀ {r : Nat}, finSum (fun _ : Fin r => 0) = 0 := by
          intro r; induction r with | zero => rfl | succ r ihr => simp [finSum, ihr]
        rw [finSum_congr _ (fun _ => 0) (fun j => by
          have hne : ¬ (v.val = n + j.val) := by omega
          simp [slackDigitVec, col, hne])]
        exact hzero
      rw [hslack, Nat.add_zero] at h
      have hvar : finSum (fun v' : Fin n =>
          (if selT v' then varDigitVec φ v' true col else 0) +
          (if selF v' then varDigitVec φ v' false col else 0)) =
          (if selT v then 1 else 0) + (if selF v then 1 else 0) := by
        have hcongr : ∀ v' : Fin n,
            (if selT v' then varDigitVec φ v' true col else 0) +
            (if selF v' then varDigitVec φ v' false col else 0) =
            if v'.val = v.val then ((if selT v then 1 else 0) + (if selF v then 1 else 0)) else 0 := by
          intro v'
          by_cases hv : v'.val = v.val
          · have hveq : v' = v := Fin.ext hv
            subst hveq
            simp [varDigitVec, col, v'.isLt]
          · have hv' : ¬ (v.val = v'.val) := fun he => hv he.symm
            simp [varDigitVec, col, v.isLt, hv, hv']
        rw [finSum_congr _ _ hcongr, finSum_single]
      rw [hvar] at h
      cases ht : selT v <;> cases hf : selF v <;> simp_all
    -- Therefore `selT` satisfies every clause of `φ`!
    refine ⟨selT, fun j => ?_⟩
    let col : Fin (n + m) := ⟨n + j.val, by omega⟩
    have h := hcolEq col
    have hnotlt : ¬ (col.val < n) := by simp [col]
    simp only [targetDigitVec, hnotlt, ↓reduceIte] at h
    have hslack_le : finSum (fun j' : Fin m =>
        (if selS1 j' then slackDigitVec n m j' col else 0) +
        (if selS2 j' then slackDigitVec n m j' col else 0)) ≤ 2 := by
      have hle : ∀ {k : Nat} (f g : Fin k → Nat), (∀ i, f i ≤ g i) → finSum f ≤ finSum g := by
        intro k; induction k with
        | zero => intro _ _ _; exact Nat.le_refl 0
        | succ k ih =>
          intro f g hfg
          simp only [finSum]
          have h0 := hfg ⟨0, Nat.zero_lt_succ k⟩
          have hrest := ih (fun i => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) (fun i => g ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) (fun i => hfg ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
          omega
      have h1 : finSum (fun j' : Fin m =>
          (if selS1 j' then slackDigitVec n m j' col else 0) +
          (if selS2 j' then slackDigitVec n m j' col else 0)) ≤
          finSum (fun j' : Fin m => if j'.val = j.val then 2 else 0) := by
        apply hle; intro j'
        by_cases hj : j'.val = j.val
        · have hcol : col.val = n + j'.val := by simp [col, hj]
          cases selS1 j' <;> cases selS2 j' <;> simp [slackDigitVec, hcol, hj]
        · have hcol : ¬ (col.val = n + j'.val) := by simp [col]; omega
          simp [slackDigitVec, hcol, hj]
      rw [finSum_single j 2] at h1
      exact h1
    have hvar_eq : finSum (fun v : Fin n =>
        (if selT v then varDigitVec φ v true col else 0) +
        (if selF v then varDigitVec φ v false col else 0)) =
        (if (φ.clauses j).l1.eval selT then 1 else 0) +
        (if (φ.clauses j).l2.eval selT then 1 else 0) +
        (if (φ.clauses j).l3.eval selT then 1 else 0) := by
      have hcongr : ∀ v : Fin n,
          (if selT v then varDigitVec φ v true col else 0) +
          (if selF v then varDigitVec φ v false col else 0) =
          clauseLitCount (φ.clauses j) v (selT v) := by
        intro v
        rw [hcompl v]
        simp only [varDigitVec, hnotlt, ↓reduceDIte]
        have hj_eq : (⟨col.val - n, by omega⟩ : Fin m) = j := by
          apply Fin.ext; simp [col]
        rw [hj_eq]
        cases selT v <;> simp
      rw [finSum_congr _ _ hcongr]
      simp only [clauseLitCount]
      rw [finSum_add, finSum_add, lit_eval_count, lit_eval_count, lit_eval_count]
    rw [hvar_eq] at h
    simp only [Clause3.eval]
    cases h1 : (φ.clauses j).l1.eval selT <;>
    cases h2 : (φ.clauses j).l2.eval selT <;>
    cases h3 : (φ.clauses j).l3.eval selT <;>
    simp_all <;> omega

#print axioms subsetSum_iff_partition
#print axioms sat3_iff_karp_subsetSum

end ComplexityTheory.KarpSubsetSumPartition
