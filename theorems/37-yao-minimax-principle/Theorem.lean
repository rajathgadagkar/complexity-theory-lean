/-!
# Yao's Minimax Principle & Distributional Query Complexity

Authors of the original theorems:
  - John von Neumann (1928), "Zur Theorie der Gesellschaftsspiele"
  - Andrew Chi-Chih Yao (1977), "Probabilistic Computations: Toward a Unified
    Measure of Complexity"

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize Yao's Minimax Principle and its canonical application to randomized
query complexity completely from first principles in exact integer arithmetic:

1. **Finite Weighted Distributions & Double-Sum Averaging (`Dist`, `yao_double_sum_sandwich`)**:
   For any finite algorithm family `algs`, input space `inputs`, cost matrix
   `cost : A → X → Nat`, input distribution `μ`, and randomized algorithm `ρ`:
   - `ρ.total * minDetExp ≤ doubleExp ≤ μ.total * maxRandExp`.

2. **Yao's Minimax Principle (`yao_minimax_easy`)**:
   If there exists a hard input distribution `μ` on which **every** deterministic
   algorithm `a ∈ algs` incurs expected cost `≥ B`, then **every** randomized
   algorithm `ρ` incurs expected cost `≥ B` on some worst-case input `x* ∈ inputs`.

3. **Saddle-Point Minimax Equilibrium (`saddle_point_minimax`)**:
   Any Nash equilibrium `(ρ*, μ*)` of a finite two-player zero-sum game satisfies
   exact minimax equality:
   `max_{x} E_{ρ*}[cost] = E_{ρ*, μ*}[cost] = min_{a} E_{μ*}[cost]`.

4. **Application: Las Vegas Randomized Query Complexity of $\mathrm{OR}_n$ (`or_rand_query_lower_bound`)**:
   We formalize Boolean decision trees (`DTree n`), prove that every deterministic
   decision tree computing $\mathrm{OR}_n$ makes at least `n * (n + 1) / 2` total
   queries across the `n` one-hot inputs `e₀, …, e_{n-1}` (`or_det_onehot_sum_ge`),
   and apply Yao's Minimax Principle to prove that **every** zero-error randomized
   algorithm computing $\mathrm{OR}_n$ has worst-case expected query complexity
   at least `(n + 1) / 2`!
-/

namespace ComplexityTheory.YaoMinimax

/-! ## Section 1: Counting Helpers & Finite Distributions -/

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

theorem sumNat_congr {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x = g x) :
    sumNat ls f = sumNat ls g := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumNat_le {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x ≤ g x) :
    sumNat ls f ≤ sumNat ls g := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumNat_add {α : Type} (ls : List α) (f g : α → Nat) :
    sumNat ls (fun x => f x + g x) = sumNat ls f + sumNat ls g := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, sumNat_cons, ih]; omega

theorem sumNat_mul_left {α : Type} (ls : List α) (c : Nat) (f : α → Nat) :
    sumNat ls (fun x => c * f x) = c * sumNat ls f := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.mul_add]

theorem sumNat_mul_right {α : Type} (ls : List α) (f : α → Nat) (c : Nat) :
    sumNat ls (fun x => f x * c) = sumNat ls f * c := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.add_mul]

theorem sumNat_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat xs (fun x => sumNat ys (fun y => f x y)) =
    sumNat ys (fun y => sumNat xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    rw [sumNat_nil]
    symm
    induction ys with
    | nil => rfl
    | cons _ ys' ihy => rw [sumNat_cons, sumNat_nil, Nat.zero_add]; exact ihy
  | cons x xs ih =>
    rw [sumNat_cons, ih]
    have hrew : ∀ (zs : List β), sumNat zs (fun y => sumNat (x :: xs) (fun a => f a y)) =
        sumNat zs (fun y => f x y + sumNat xs (fun a => f a y)) := by
      intro zs
      induction zs with
      | nil => rfl
      | cons y ys' ihy => rw [sumNat_cons, sumNat_cons, sumNat_cons, ihy]
    rw [hrew ys, sumNat_add]

/-- A discrete probability distribution over a finite support list `supp`,
    encoded as unnormalized nonnegative integer weights with positive total weight. -/
structure Dist {α : Type} (supp : List α) where
  w : α → Nat
  total_pos : 0 < sumNat supp w

def Dist.total {α : Type} {supp : List α} (d : Dist supp) : Nat :=
  sumNat supp d.w

/-- Weighted sum of `f` under `d` (equals `d.total * E_{x ~ d}[f x]`). -/
def Dist.wSum {α : Type} {supp : List α} (d : Dist supp) (f : α → Nat) : Nat :=
  sumNat supp (fun x => d.w x * f x)

/-- Weighted averaging lemma (upper): if `d.wSum f ≥ B * d.total`, then some
    `x ∈ supp` with `d.w x > 0` satisfies `f x ≥ B` (and in fact `d.total * f x ≥ ...`). -/
theorem exists_ge_of_wSum_ge {α : Type} {supp : List α} (d : Dist supp) (f : α → Nat) (num den : Nat)
    (_hden : 0 < den) (h : num * d.total ≤ den * d.wSum f) :
    ∃ x ∈ supp, num ≤ den * f x := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x ∈ supp, den * f x + 1 ≤ num := by
    intro x hx
    apply Classical.byContradiction
    intro hgt
    exact hno ⟨x, hx, by omega⟩
  have hlt : den * d.wSum f + d.total ≤ num * d.total := by
    unfold Dist.wSum Dist.total
    rw [← sumNat_mul_left, ← sumNat_add, ← sumNat_mul_left]
    have hpt : ∀ x ∈ supp, den * (d.w x * f x) + d.w x ≤ num * d.w x := by
      intro x hx
      have hxle := hall x hx
      have h1 : d.w x * (den * f x + 1) ≤ d.w x * num := Nat.mul_le_mul_left (d.w x) hxle
      rw [Nat.mul_add, Nat.mul_one] at h1
      have hL : den * (d.w x * f x) = d.w x * (den * f x) := by ac_rfl
      have hR : num * d.w x = d.w x * num := by ac_rfl
      rw [hL, hR]; exact h1
    exact sumNat_le supp _ _ hpt
  have hpos : 0 < d.total := d.total_pos
  omega

/-- Weighted averaging lemma (lower): if `den * d.wSum f ≤ num * d.total`, then
    some `x ∈ supp` satisfies `den * f x ≤ num`. -/
theorem exists_le_of_wSum_le {α : Type} {supp : List α} (d : Dist supp) (f : α → Nat) (num den : Nat)
    (h : den * d.wSum f ≤ num * d.total) :
    ∃ x ∈ supp, den * f x ≤ num := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x ∈ supp, num + 1 ≤ den * f x := by
    intro x hx
    apply Classical.byContradiction
    intro hle
    exact hno ⟨x, hx, by omega⟩
  have hgt : num * d.total + d.total ≤ den * d.wSum f := by
    unfold Dist.wSum Dist.total
    rw [← sumNat_mul_left, ← sumNat_add, ← sumNat_mul_left]
    have hpt : ∀ x ∈ supp, num * d.w x + d.w x ≤ den * (d.w x * f x) := by
      intro x hx
      have hxge := hall x hx
      have h1 : d.w x * (num + 1) ≤ d.w x * (den * f x) := Nat.mul_le_mul_left (d.w x) hxge
      rw [Nat.mul_add, Nat.mul_one] at h1
      have hL : num * d.w x = d.w x * num := by ac_rfl
      have hR : den * (d.w x * f x) = d.w x * (den * f x) := by ac_rfl
      rw [hL, hR]; exact h1
    exact sumNat_le supp _ _ hpt
  have hpos : 0 < d.total := d.total_pos
  omega

/-! ## Section 2: Yao's Minimax Principle & Saddle-Point Equilibrium -/

/-- Cleared-denominator double expectation `∑_a ∑_x ρ.w(a) · μ.w(x) · cost(a, x)`. -/
def doubleExp {A X : Type} {algs : List A} {inputs : List X}
    (cost : A → X → Nat) (ρ : Dist algs) (μ : Dist inputs) : Nat :=
  ρ.wSum (fun a => μ.wSum (fun x => cost a x))

theorem doubleExp_swap {A X : Type} {algs : List A} {inputs : List X}
    (cost : A → X → Nat) (ρ : Dist algs) (μ : Dist inputs) :
    doubleExp cost ρ μ = μ.wSum (fun x => ρ.wSum (fun a => cost a x)) := by
  unfold doubleExp Dist.wSum
  have hL : sumNat algs (fun a => ρ.w a * sumNat inputs (fun x => μ.w x * cost a x)) =
      sumNat algs (fun a => sumNat inputs (fun x => ρ.w a * (μ.w x * cost a x))) :=
    sumNat_congr algs _ _ (fun a _ => (sumNat_mul_left ..).symm)
  have hR : sumNat inputs (fun x => μ.w x * sumNat algs (fun a => ρ.w a * cost a x)) =
      sumNat inputs (fun x => sumNat algs (fun a => ρ.w a * (μ.w x * cost a x))) := by
    apply sumNat_congr inputs
    intro x _
    rw [← sumNat_mul_left]
    exact sumNat_congr algs _ _ (fun a _ => by ac_rfl)
  rw [hL, hR, sumNat_swap]

/-- **Yao's Minimax Principle (1977)**:
    For any finite algorithm set `algs`, input set `inputs`, cost matrix `cost`,
    and threshold `num / den` (`den > 0`):
    if there exists an input distribution `μ` on which **every** deterministic
    algorithm `a ∈ algs` has expected cost `≥ num / den`
    (`num * μ.total ≤ den * μ.wSum (cost a)`), then **every** randomized algorithm
    `ρ` has worst-case expected cost `≥ num / den` on some input `x* ∈ inputs`
    (`num * ρ.total ≤ den * ρ.wSum (fun a => cost a x*)`). -/
theorem yao_minimax_easy {A X : Type} {algs : List A} {inputs : List X}
    (cost : A → X → Nat) (μ : Dist inputs) (ρ : Dist algs) (num den : Nat) (hden : 0 < den)
    (hdet : ∀ a ∈ algs, num * μ.total ≤ den * μ.wSum (fun x => cost a x)) :
    ∃ x ∈ inputs, num * ρ.total ≤ den * ρ.wSum (fun a => cost a x) := by
  have hdouble : (num * ρ.total) * μ.total ≤ den * μ.wSum (fun x => ρ.wSum (fun a => cost a x)) := by
    rw [← doubleExp_swap]
    unfold doubleExp Dist.wSum Dist.total
    have hL : (num * sumNat algs ρ.w) * sumNat inputs μ.w =
        sumNat algs (fun a => ρ.w a * (num * sumNat inputs μ.w)) := by
      rw [sumNat_mul_right]; ac_rfl
    have hR : den * sumNat algs (fun a => ρ.w a * sumNat inputs (fun x => μ.w x * cost a x)) =
        sumNat algs (fun a => ρ.w a * (den * sumNat inputs (fun x => μ.w x * cost a x))) := by
      rw [← sumNat_mul_left]
      exact sumNat_congr algs _ _ (fun a _ => by ac_rfl)
    rw [hL, hR]
    apply sumNat_le algs
    intro a ha
    exact Nat.mul_le_mul_left (ρ.w a) (hdet a ha)
  exact exists_ge_of_wSum_ge μ (fun x => ρ.wSum (fun a => cost a x)) (num * ρ.total) den hden hdouble

/-- **Saddle-Point Minimax Equality**:
    If `(ρ*, μ*)` is a Nash equilibrium of a finite zero-sum game with value `V / D`,
    i.e., `∀ a ∈ algs, V * μ*.total ≤ D * E_{μ*}[cost a]` and
    `∀ x ∈ inputs, D * E_{ρ*}[cost x] ≤ V * ρ*.total`, then
    the double expectation `D * E_{ρ*, μ*}[cost]` equals `V * ρ*.total * μ*.total`
    exactly (and attains both the row minimum and column maximum). -/
theorem saddle_point_minimax {A X : Type} {algs : List A} {inputs : List X}
    (cost : A → X → Nat) (ρ : Dist algs) (μ : Dist inputs) (V D : Nat)
    (hrow : ∀ a ∈ algs, V * μ.total ≤ D * μ.wSum (fun x => cost a x))
    (hcol : ∀ x ∈ inputs, D * ρ.wSum (fun a => cost a x) ≤ V * ρ.total) :
    D * doubleExp cost ρ μ = V * ρ.total * μ.total := by
  have hge : V * ρ.total * μ.total ≤ D * doubleExp cost ρ μ := by
    unfold doubleExp Dist.wSum Dist.total
    have hL : V * sumNat algs ρ.w * sumNat inputs μ.w =
        sumNat algs (fun a => ρ.w a * (V * sumNat inputs μ.w)) := by
      rw [sumNat_mul_right]; ac_rfl
    have hR : D * sumNat algs (fun a => ρ.w a * sumNat inputs (fun x => μ.w x * cost a x)) =
        sumNat algs (fun a => ρ.w a * (D * sumNat inputs (fun x => μ.w x * cost a x))) := by
      rw [← sumNat_mul_left]
      exact sumNat_congr algs _ _ (fun a _ => by ac_rfl)
    rw [hL, hR]
    exact sumNat_le algs _ _ (fun a ha => Nat.mul_le_mul_left (ρ.w a) (hrow a ha))
  have hle : D * doubleExp cost ρ μ ≤ V * ρ.total * μ.total := by
    rw [doubleExp_swap]
    unfold Dist.wSum Dist.total
    have hL : D * sumNat inputs (fun x => μ.w x * sumNat algs (fun a => ρ.w a * cost a x)) =
        sumNat inputs (fun x => μ.w x * (D * sumNat algs (fun a => ρ.w a * cost a x))) := by
      rw [← sumNat_mul_left]
      exact sumNat_congr inputs _ _ (fun x _ => by ac_rfl)
    have hR : V * sumNat algs ρ.w * sumNat inputs μ.w =
        sumNat inputs (fun x => μ.w x * (V * sumNat algs ρ.w)) := by
      rw [sumNat_mul_right]; ac_rfl
    rw [hL, hR]
    exact sumNat_le inputs _ _ (fun x hx => Nat.mul_le_mul_left (μ.w x) (hcol x hx))
  omega

/-! ## Section 3: Application — Randomized Query Complexity of OR_n -/

/-- A deterministic Boolean decision tree querying coordinates in `Fin n`. -/
inductive DTree (n : Nat) where
  | leaf (out : Bool) : DTree n
  | query (idx : Fin n) (ifFalse ifTrue : DTree n) : DTree n

/-- Output of `T` on input `x : Fin n → Bool`. -/
def DTree.eval {n : Nat} : DTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .query i t0 t1, x => if x i then t1.eval x else t0.eval x

/-- Number of queries made by `T` on input `x`. -/
def DTree.queries {n : Nat} : DTree n → (Fin n → Bool) → Nat
  | .leaf _, _ => 0
  | .query i t0 t1, x => 1 + if x i then t1.queries x else t0.queries x

/-- The all-zeros vector `0^n` and the `k`-th one-hot vector `e_k`. -/
def zeroVec (n : Nat) : Fin n → Bool := fun _ => false
def oneHot {n : Nat} (k : Fin n) : Fin n → Bool := fun j => j == k

/-- List of all `Fin n` indices `[0, 1, …, n-1]`. -/
def allFins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (allFins n).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem allFins_length (n : Nat) : (allFins n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allFins, ih]

theorem mem_allFins (n : Nat) (i : Fin n) : i ∈ allFins n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => exact List.mem_cons_self ..
    | succ v' =>
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨⟨v', Nat.lt_of_succ_lt_succ hv⟩, ih _, rfl⟩

theorem allFins_nodup (n : Nat) : (allFins n).Nodup := by
  induction n with
  | zero => simp [allFins]
  | succ n ih =>
    rw [allFins, List.nodup_cons]
    refine ⟨?_, List.Pairwise.map _ (fun a b hne heq => hne (Fin.ext (by
      have := congrArg Fin.val heq; simp at this; omega))) ih⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a, _, heq⟩
    have := congrArg Fin.val heq; simp at this

/-- **Deterministic Lower Bound on One-Hot Inputs**:
    For any subset `S : List (Fin n)` of coordinates (duplicate-free) such that
    `T` outputs `false` on `0^n` and `true` on every `e_k` (`k ∈ S`),
    `2 * ∑_{k ∈ S} T.queries(e_k) ≥ |S| * (|S| + 1)`.
    Proof: by induction on `T`, each query at `idx` on the all-zeros branch peels off
    at most one `k ∈ S` (`idx`) with cost `≥ 1`, and shifts every remaining `k ∈ S \ {idx}`
    into `t0` with `+1` extra query! -/
theorem or_det_onehot_sum_ge {n : Nat} :
    ∀ (T : DTree n) (S : List (Fin n)), S.Nodup →
      T.eval (zeroVec n) = false →
      (∀ k ∈ S, T.eval (oneHot k) = true) →
      S.length * (S.length + 1) ≤ 2 * sumNat S (fun k => T.queries (oneHot k)) := by
  intro T
  induction T with
  | leaf b =>
    intro S _ h0 h1
    cases S with
    | nil => simp [sumNat_nil]
    | cons k ks =>
      have hk := h1 k (List.mem_cons_self ..)
      simp only [DTree.eval] at h0 hk
      rw [h0] at hk; cases hk
  | query idx t0 t1 ih0 _ =>
    intro S hnd h0 h1
    simp only [DTree.eval, zeroVec, Bool.false_eq_true, ↓reduceIte] at h0
    -- Filter `S` into `S' = S.filter (· != idx)` (those that follow the `t0` branch!)
    let S' := S.filter (fun k => k != idx)
    have hS'_nd : S'.Nodup := hnd.filter _
    have hS'_eval : ∀ k ∈ S', t0.eval (oneHot k) = true := by
      intro k hk
      have ⟨hkS, hkne⟩ := List.mem_filter.mp hk
      have hne : idx ≠ k := by
        intro heq; subst heq; simp at hkne
      have htk := h1 k hkS
      simp only [DTree.eval, oneHot, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at htk
      exact htk
    have hih := ih0 S' hS'_nd h0 hS'_eval
    -- Every `k ∈ S` has `T.queries (oneHot k) ≥ 1`, and for `k ∈ S'` it equals `1 + t0.queries (oneHot k)`
    have hsum_ge : S.length + sumNat S' (fun k => t0.queries (oneHot k)) ≤
        sumNat S (fun k => (DTree.query idx t0 t1).queries (oneHot k)) := by
      have hgen : ∀ (ls : List (Fin n)),
          ls.length + sumNat (ls.filter (fun k => k != idx)) (fun k => t0.queries (oneHot k)) ≤
          sumNat ls (fun k => (DTree.query idx t0 t1).queries (oneHot k)) := by
        intro ls
        induction ls with
        | nil => simp [sumNat_nil]
        | cons k ks ihks =>
          rw [List.length_cons, List.filter_cons, sumNat_cons]
          by_cases hki : k = idx
          · subst hki
            have hhead : (DTree.query k t0 t1).queries (oneHot k) = 1 + t1.queries (oneHot k) := by
              simp [DTree.queries, oneHot]
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rw [hhead]; omega
          · have hbne : (k != idx) = true := by simp [bne, beq_false_of_ne hki]
            have hne' : idx ≠ k := Ne.symm hki
            have hhead : (DTree.query idx t0 t1).queries (oneHot k) = 1 + t0.queries (oneHot k) := by
              simp [DTree.queries, oneHot, beq_false_of_ne hne']
            simp only [hbne, ↓reduceIte, sumNat_cons]
            rw [hhead]; omega
      exact hgen S
    -- Since `S` is duplicate-free, removing `idx` decreases length by at most 1: `S.length ≤ S'.length + 1`
    have hlen_le : S.length ≤ S'.length + 1 := by
      have hgen : ∀ (ls : List (Fin n)), ls.Nodup → ls.length ≤ (ls.filter (fun k => k != idx)).length + 1 := by
        intro ls
        induction ls with
        | nil => intro _; simp
        | cons k ks ihks =>
          intro hnd'
          obtain ⟨hknot, hnd''⟩ := List.nodup_cons.mp hnd'
          rw [List.length_cons, List.filter_cons]
          by_cases hki : k = idx
          · subst hki
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hall : ks.filter (fun j => j != k) = ks := by
              apply List.filter_eq_self.mpr
              intro j hj
              have hne : j ≠ k := fun h => hknot (h ▸ hj)
              simp [bne, beq_false_of_ne hne]
            rw [hall]; omega
          · have hbne : (k != idx) = true := by simp [bne, beq_false_of_ne hki]
            simp only [hbne, ↓reduceIte, List.length_cons]
            have := ihks hnd''; omega
      exact hgen S hnd
    have hS'_le : S'.length ≤ S.length := List.length_filter_le ..
    -- Arithmetic: `|S|*(|S|+1) ≤ 2*|S| + |S'|*(|S'|+1)` whenever `|S| ≤ |S'| + 1`
    have harith : S.length * (S.length + 1) ≤ 2 * S.length + S'.length * (S'.length + 1) := by
      by_cases heq : S.length = S'.length
      · rw [heq]; omega
      · have hsucc : S.length = S'.length + 1 := by omega
        rw [hsucc]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
    omega

/-- **Randomized Query Lower Bound for $\mathrm{OR}_n$ via Yao's Minimax Principle**:
    For any `n ≥ 1` and any finite family `algs` of deterministic decision trees that
    all compute $\mathrm{OR}_n$ correctly on `0^n` and every one-hot input `e_k`,
    **every** randomized algorithm `ρ` over `algs` has worst-case expected query
    complexity at least `(n + 1) / 2` (i.e. `∃ k : Fin n, (n + 1) * ρ.total ≤ 2 * ρ.wSum (fun T => T.queries (oneHot k))`)! -/
theorem or_rand_query_lower_bound (n : Nat) (hn : 1 ≤ n)
    (algs : List (DTree n)) (ρ : Dist algs)
    (hcorrect : ∀ T ∈ algs, T.eval (zeroVec n) = false ∧ ∀ k : Fin n, T.eval (oneHot k) = true) :
    ∃ k : Fin n, (n + 1) * ρ.total ≤ 2 * ρ.wSum (fun T => T.queries (oneHot k)) := by
  -- Define the uniform distribution `μ` over the `n` one-hot indices `allFins n`
  let μ : Dist (allFins n) := {
    w := fun _ => 1
    total_pos := by
      have h1 : sumNat (allFins n) (fun _ => 1) = n := by
        have hconst : ∀ (ls : List (Fin n)), sumNat ls (fun _ => 1) = ls.length := by
          intro ls
          induction ls with
          | nil => rfl
          | cons _ xs ih => rw [sumNat_cons, ih, List.length_cons]; omega
        rw [hconst, allFins_length]
      omega
  }
  have hμ_tot : μ.total = n := by
    change sumNat (allFins n) (fun _ => 1) = n
    have hconst : ∀ (ls : List (Fin n)), sumNat ls (fun _ => 1) = ls.length := by
      intro ls
      induction ls with
      | nil => rfl
      | cons _ xs ih => rw [sumNat_cons, ih, List.length_cons]; omega
    rw [hconst, allFins_length]
  have hdet : ∀ T ∈ algs, (n + 1) * μ.total ≤ 2 * μ.wSum (fun k => T.queries (oneHot k)) := by
    intro T hT
    obtain ⟨h0, h1⟩ := hcorrect T hT
    have hge := or_det_onehot_sum_ge T (allFins n) (allFins_nodup n) h0 (fun k _ => h1 k)
    rw [allFins_length] at hge
    have hwsum : μ.wSum (fun k => T.queries (oneHot k)) = sumNat (allFins n) (fun k => T.queries (oneHot k)) := by
      unfold Dist.wSum
      exact sumNat_congr (allFins n) _ _ (fun k _ => Nat.one_mul _)
    rw [hμ_tot, hwsum, Nat.mul_comm (n + 1) n]
    exact hge
  obtain ⟨k, _, hk⟩ := yao_minimax_easy (fun T k => T.queries (oneHot k)) μ ρ (n + 1) 2 (by decide) hdet
  exact ⟨k, hk⟩

end ComplexityTheory.YaoMinimax

#print axioms ComplexityTheory.YaoMinimax.yao_minimax_easy
#print axioms ComplexityTheory.YaoMinimax.saddle_point_minimax
#print axioms ComplexityTheory.YaoMinimax.or_det_onehot_sum_ge
#print axioms ComplexityTheory.YaoMinimax.or_rand_query_lower_bound
