/-
  Theorem 120: Yao's Next-Bit Test Theorem (1982)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Andrew C. Yao (1982) proved that a distribution `G` over `{0, 1}^n` is
  computationally indistinguishable from the uniform distribution `U_n` if and
  only if `G` passes the **next-bit test** (no efficient predictor can guess
  bit `i` given prefix `(G₀, ..., G_{i-1})` with advantage `> ε / n`).

  We formalize the complete hybrid-argument theorem over `Fin n → Bool`:
    1. `hybridVec i g u`: The `i`-th hybrid distribution taking the first `i`
       bits from generator sample `g` and the remaining `n - i` bits from
       uniform sample `u`.
    2. `hybrid_telescope`: Exact telescoping sum identity —
         `E[D(H_n)] - E[D(H_0)] = ∑_{i=0}^{n-1} (E[D(H_{i+1})] - E[D(H_i)])`.
    3. `nextBit_advantage_eq_hybrid_gap`: For each `i < n`, define the randomized
       next-bit predictor `P_i(prefix, suffix, r)` that runs `D` on
       `(prefix, r, suffix)` and predicts `r` if `D = true` and `!r` if `D = false`.
       We prove the EXACT integer identity:
         `2 · Pr[P_i(g, u, r) = g_i] - 1 = E[D(H_{i+1})] - E[D(H_i)]`!
    4. `yao_next_bit_theorem` (Yao 1982):
       If `D` distinguishes `G` from `U_n` with advantage `Δ` (i.e.,
       `E[D(G)] - E[D(U_n)] ≥ Δ` in cleared-denominator integer sums), then
       there exists an index `i < n` whose next-bit predictor `P_i` achieves
       prediction advantage at least `Δ / n` (cleared: `n · Adv(P_i) ≥ Δ`)!
-/

namespace ComplexityTheory.YaoNextBitTest

/-- Integer sum over a list. -/
def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => f a + sumL t f

private theorem sumL_add {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x + g x) = sumL l f + sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumL, ih]; omega

private theorem sumL_sub {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x - g x) = sumL l f - sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumL, ih]; omega

private theorem sumL_congr {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumL]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Indicator `0` or `1` for a Boolean. -/
def ind (b : Bool) : Int := if b then 1 else 0

/-- Hybrid string `hybridVec i g u`: first `i` bits from `g`, remaining from `u`. -/
def hybridVec {n : Nat} (i : Nat) (g u : Fin n → Bool) : Fin n → Bool :=
  fun j => if j.val < i then g j else u j

private theorem hybridVec_zero {n : Nat} (g u : Fin n → Bool) :
    hybridVec 0 g u = u := by
  funext j; simp [hybridVec]

private theorem hybridVec_n {n : Nat} (g u : Fin n → Bool) :
    hybridVec n g u = g := by
  funext j; simp [hybridVec, j.isLt]

/-- Overwrite coordinate `i` of `x` with bit `b`. -/
def setBit {n : Nat} (x : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => if j == i then b else x j

/-- Yao's next-bit predictor at index `i : Fin n` given distinguisher `D`,
    random bit `r : Bool`, generator prefix `g`, and uniform suffix `u`:
    feeds `setBit (hybridVec i.val g u) i r` to `D`; if `D` outputs `true`,
    predicts `r`, otherwise predicts `!r`. -/
def yaoPredictor {n : Nat} (D : (Fin n → Bool) → Bool) (i : Fin n)
    (g u : Fin n → Bool) (r : Bool) : Bool :=
  if D (setBit (hybridVec i.val g u) i r) then r else !r

/-- Theorem 1 (Pointwise Next-Bit Predictor Advantage Identity):
    For fixed `g, u` and index `i : Fin n`, averaging over `r ∈ {false, true}`:
      `∑_{r ∈ {false, true}} (2 · ind(yaoPredictor D i g u r == g i) - 1) =
       2 · ind(D (hybridVec (i + 1) g u)) - (ind(D (setBit (hybridVec i g u) i false)) +
                                             ind(D (setBit (hybridVec i g u) i true)))`.
    Notice that the RHS is EXACTLY `2 · (ind(D(H_{i+1})) - E_{u_i}[ind(D(H_i))])`! -/
theorem pointwise_nextBit_identity {n : Nat} (D : (Fin n → Bool) → Bool) (i : Fin n)
    (g u : Fin n → Bool) :
    (2 * ind (yaoPredictor D i g u false == g i) - 1) +
    (2 * ind (yaoPredictor D i g u true == g i) - 1) =
    4 * ind (D (hybridVec (i.val + 1) g u)) -
    2 * (ind (D (setBit (hybridVec i.val g u) i false)) +
         ind (D (setBit (hybridVec i.val g u) i true))) := by
  have hhyb : hybridVec (i.val + 1) g u = setBit (hybridVec i.val g u) i (g i) := by
    funext j
    unfold hybridVec setBit
    by_cases hji : j = i
    · subst hji; simp
    · have hbeq : (j == i) = false := beq_false_of_ne hji
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hiff : (j.val < i.val + 1) ↔ (j.val < i.val) := by omega
      by_cases hlt : j.val < i.val
      · simp [hbeq, hlt, hiff.mpr hlt]
      · have hnot : ¬ (j.val < i.val + 1) := fun h => hlt (hiff.mp h)
        simp [hbeq, hlt, hnot]
  rw [hhyb]
  unfold yaoPredictor ind
  cases hgi : g i <;>
    cases h0 : D (setBit (hybridVec i.val g u) i false) <;>
    cases h1 : D (setBit (hybridVec i.val g u) i true) <;>
    rfl

/-- Expectation-sum of `f` over a finite list of generator samples `G` and uniform samples `U`. -/
def avgSum {α β : Type} (G : List α) (U : List β) (f : α → β → Int) : Int :=
  sumL G (fun g => sumL U (fun u => f g u))

/-- A uniform sample list `U` over `Fin n → Bool` is coordinate-balanced if for
    every `i : Fin n` and function `h`, `2 · ∑_{u ∈ U} h u = ∑_{u ∈ U} (h (setBit u i false) + h (setBit u i true))`.
    (This holds automatically for `allVecs n`, or any product distribution where each bit is uniform!) -/
def CoordUniform {n : Nat} (U : List (Fin n → Bool)) : Prop :=
  ∀ (i : Fin n) (h : (Fin n → Bool) → Int),
    2 * sumL U h = sumL U (fun u => h (setBit u i false) + h (setBit u i true))

/-- Helper: `hybridVec` expectation telescoping sum. -/
theorem hybrid_telescope {n : Nat} (D : (Fin n → Bool) → Bool)
    (G U : List (Fin n → Bool)) :
    let H (k : Nat) := avgSum G U (fun g u => ind (D (hybridVec k g u)))
    H n - H 0 = sumL (List.finRange n) (fun i => H (i.val + 1) - H i.val) := by
  intro H
  have aux : ∀ (m : Nat) (f : Nat → Int),
      f m - f 0 = sumL (List.range m) (fun k => f (k + 1) - f k) := by
    intro m f
    induction m with
    | zero => simp [sumL]
    | succ k ih =>
      have hrange : List.range (k + 1) = List.range k ++ [k] := List.range_succ
      have happ : ∀ (l1 l2 : List Nat) (h : Nat → Int),
          sumL (l1 ++ l2) h = sumL l1 h + sumL l2 h := by
        intro l1 l2 h
        induction l1 with
        | nil => simp [sumL]
        | cons a t iht => simp only [List.cons_append, sumL, iht]; omega
      rw [hrange, happ, ← ih]
      simp only [sumL, Int.add_zero]
      omega
  have hfin : sumL (List.finRange n) (fun i => H (i.val + 1) - H i.val) =
      sumL (List.range n) (fun k => H (k + 1) - H k) := by
    have hmap : (List.finRange n).map Fin.val = List.range n := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    rw [← hmap]
    have auxm : ∀ (l : List (Fin n)) (g : Nat → Int),
        sumL (l.map Fin.val) g = sumL l (fun i => g i.val) := by
      intro l g
      induction l with
      | nil => rfl
      | cons a t iht => simp [sumL, iht]
    rw [auxm]
  rw [hfin]
  exact aux n H

/-- Theorem 2 (Exact Next-Bit Advantage = Hybrid Gap):
    For any coordinate-uniform sample space `U` and generator sample space `G`,
    the cleared-denominator advantage of `yaoPredictor D i` equals `4 · (H(i+1) - H(i))`. -/
theorem nextBit_advantage_eq_hybrid_gap {n : Nat} (D : (Fin n → Bool) → Bool)
    (G U : List (Fin n → Bool)) (hU : CoordUniform U) (i : Fin n) :
    avgSum G U (fun g u =>
      (2 * ind (yaoPredictor D i g u false == g i) - 1) +
      (2 * ind (yaoPredictor D i g u true == g i) - 1)) =
    4 * (avgSum G U (fun g u => ind (D (hybridVec (i.val + 1) g u))) -
         avgSum G U (fun g u => ind (D (hybridVec i.val g u)))) := by
  unfold avgSum
  rw [← sumL_sub]
  have hmul : ∀ (c : Int) (l : List (Fin n → Bool)) (f : (Fin n → Bool) → Int),
      c * sumL l f = sumL l (fun x => c * f x) := by
    intro c l f; induction l with | nil => simp [sumL] | cons a t ih => simp only [sumL, Int.mul_add, ih]
  rw [hmul 4]
  apply sumL_congr; intro g _
  rw [← sumL_sub]
  have h1 : sumL U (fun u =>
      (2 * ind (yaoPredictor D i g u false == g i) - 1) +
      (2 * ind (yaoPredictor D i g u true == g i) - 1)) =
      sumL U (fun u => 4 * ind (D (hybridVec (i.val + 1) g u))) -
      sumL U (fun u => 2 * (ind (D (setBit (hybridVec i.val g u) i false)) +
                            ind (D (setBit (hybridVec i.val g u) i true)))) := by
    rw [← sumL_sub]
    apply sumL_congr; intro u _
    exact pointwise_nextBit_identity D i g u
  rw [h1]
  have hset : ∀ (u : Fin n → Bool) (b : Bool),
      setBit (hybridVec i.val g u) i b = hybridVec i.val g (setBit u i b) := by
    intro u b; funext j
    unfold setBit hybridVec
    by_cases hji : j = i
    · subst hji; simp
    · have hbeq : (j == i) = false := beq_false_of_ne hji
      simp [hbeq]
  have h2 : sumL U (fun u => 2 * (ind (D (setBit (hybridVec i.val g u) i false)) +
                                  ind (D (setBit (hybridVec i.val g u) i true)))) =
      4 * sumL U (fun u => ind (D (hybridVec i.val g u))) := by
    rw [← hmul 2]
    have hinner : sumL U (fun u => ind (D (setBit (hybridVec i.val g u) i false)) +
                                   ind (D (setBit (hybridVec i.val g u) i true))) =
        2 * sumL U (fun u => ind (D (hybridVec i.val g u))) := by
      rw [hU i (fun u => ind (D (hybridVec i.val g u)))]
      apply sumL_congr; intro u _
      rw [hset u false, hset u true]
    rw [hinner, ← Int.mul_assoc]; rfl
  rw [h2, ← hmul 4, ← Int.mul_sub, sumL_sub]

/-- Theorem 3 (Yao's Next-Bit Test Theorem, 1982):
    If `n > 0` and distinguisher `D` achieves advantage `≥ Δ` between `G` and `U`
    (`E[D(G)] - E[D(U)] ≥ Δ`), then there exists an index `i : Fin n` such that
    `yaoPredictor D i` achieves prediction advantage at least `Δ / n`
    (cleared: `n · Adv(P_i) ≥ 4 · Δ`, i.e., `Pr[P_i = g_i] - 1/2 ≥ Δ / n`)! -/
theorem yao_next_bit_theorem {n : Nat} (hn : 0 < n) (D : (Fin n → Bool) → Bool)
    (G U : List (Fin n → Bool)) (hU : CoordUniform U) (Δ : Int)
    (hadv : Δ ≤ avgSum G U (fun g _ => ind (D g)) - avgSum G U (fun _ u => ind (D u))) :
    ∃ i : Fin n,
      4 * Δ ≤ (n : Int) * avgSum G U (fun g u =>
        (2 * ind (yaoPredictor D i g u false == g i) - 1) +
        (2 * ind (yaoPredictor D i g u true == g i) - 1)) := by
  let adv (i : Fin n) : Int :=
    avgSum G U (fun g u =>
      (2 * ind (yaoPredictor D i g u false == g i) - 1) +
      (2 * ind (yaoPredictor D i g u true == g i) - 1))
  have htot : 4 * Δ ≤ sumL (List.finRange n) adv := by
    have hsum : sumL (List.finRange n) adv =
        4 * (avgSum G U (fun g _ => ind (D g)) - avgSum G U (fun _ u => ind (D u))) := by
      have h1 : sumL (List.finRange n) adv =
          sumL (List.finRange n) (fun i =>
            4 * (avgSum G U (fun g u => ind (D (hybridVec (i.val + 1) g u))) -
                 avgSum G U (fun g u => ind (D (hybridVec i.val g u))))) :=
        sumL_congr _ (fun i _ => nextBit_advantage_eq_hybrid_gap D G U hU i)
      have hmul : ∀ (l : List (Fin n)) (f : Fin n → Int),
          sumL l (fun i => 4 * f i) = 4 * sumL l f := by
        intro l f; induction l with | nil => simp [sumL] | cons a t ih => simp only [sumL, ih, Int.mul_add]
      rw [h1, hmul, ← hybrid_telescope D G U]
      congr 1
      have hGn : avgSum G U (fun g u => ind (D (hybridVec n g u))) = avgSum G U (fun g _ => ind (D g)) := by
        unfold avgSum; apply sumL_congr; intro g _; apply sumL_congr; intro u _; dsimp only; rw [hybridVec_n]
      have hU0 : avgSum G U (fun g u => ind (D (hybridVec 0 g u))) = avgSum G U (fun _ u => ind (D u)) := by
        unfold avgSum; apply sumL_congr; intro g _; apply sumL_congr; intro u _; dsimp only; rw [hybridVec_zero]
      dsimp only; rw [hGn, hU0]
    rw [hsum]; omega
  -- Averaging over the nonempty list `List.finRange n`: some `i` satisfies `n * adv i ≥ sumL adv`.
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hmax : ∀ (l : List (Fin n)), l ≠ [] → ∃ i ∈ l, sumL l adv ≤ (l.length : Int) * adv i := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil => exact ⟨a, List.mem_cons_self, by simp [sumL]⟩
      | cons b rest =>
        let t' := b :: rest
        obtain ⟨i, himem, hile⟩ := ih (List.cons_ne_nil b rest)
        have hile' : sumL t' adv ≤ (t'.length : Int) * adv i := hile
        have hlen : ((a :: t').length : Int) = (t'.length : Int) + 1 := by simp [List.length_cons]
        by_cases hcmp : adv a ≤ adv i
        · refine ⟨i, List.mem_cons_of_mem a himem, ?_⟩
          change adv a + sumL t' adv ≤ ((a :: t').length : Int) * adv i
          rw [hlen, Int.add_mul, Int.one_mul]; omega
        · refine ⟨a, List.mem_cons_self, ?_⟩
          have hge : adv i ≤ adv a := by omega
          have hmul : (t'.length : Int) * adv i ≤ (t'.length : Int) * adv a :=
            Int.mul_le_mul_of_nonneg_left hge (Int.natCast_nonneg _)
          change adv a + sumL t' adv ≤ ((a :: t').length : Int) * adv a
          rw [hlen, Int.add_mul, Int.one_mul]; omega
  obtain ⟨i, _, hile⟩ := hmax (List.finRange n) hne
  rw [List.length_finRange] at hile
  exact ⟨i, Int.le_trans htot hile⟩

end ComplexityTheory.YaoNextBitTest

#print axioms ComplexityTheory.YaoNextBitTest.pointwise_nextBit_identity
#print axioms ComplexityTheory.YaoNextBitTest.hybrid_telescope
#print axioms ComplexityTheory.YaoNextBitTest.nextBit_advantage_eq_hybrid_gap
#print axioms ComplexityTheory.YaoNextBitTest.yao_next_bit_theorem
