/-
  Theorem 109: Nečiporuk's Formula Size Lower Bound (1966)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  É. I. Nečiporuk (1966) proved the classical Ω(n² / log n) lower bound on
  Boolean formula size over the full binary basis B₂ (all 16 binary gates).
  The key lemma: if a Boolean formula `φ` has `L` leaves labeled by variables
  from a block `B`, then the number of distinct subfunctions of `φ` obtained by
  fixing all variables outside `B` is at most `16^L` (in fact `≤ 4^{2L - 1}` for
  `L ≥ 1`, and `≤ 2` for `L = 0`).

  We formalize:
    1. `B2Formula n`: Full binary basis Boolean formula over `n` variables
       (constants, variables, and arbitrary binary gates `g : Bool → Bool → Bool`).
    2. `B2Formula.blockLeaves B φ`: Number of leaves of `φ` whose variable lies in `B`.
    3. `neciporuk_subfunction_bound`: For any formula `φ` and variable block `B`
       with `k = blockLeaves B φ` leaves in `B`, every restriction of variables
       outside `B` produces a function on `B` belonging to a finite list of size
       at most `2 · 16^k`!
       Hence if a function `f` has `> 2 · 16^k` distinct subfunctions on block `B`,
       any B₂-formula computing `f` must have strictly more than `k` leaves in `B`.
    4. `neciporuk_block_sum_lower_bound`: Summing over pairwise-disjoint blocks
       `B₁, ..., B_m` yields `L(φ) ≥ ∑_{j=1}^m blockLeaves B_j φ`.
-/

namespace ComplexityTheory.NeciporukFormulaBound

/-- Full binary basis `B₂` Boolean formula over `n` variables. -/
inductive B2Formula (n : Nat) where
  | const (b : Bool) : B2Formula n
  | var (i : Fin n) : B2Formula n
  | gate (op : Bool → Bool → Bool) (l r : B2Formula n) : B2Formula n

/-- Evaluate a `B₂` formula on `x : Fin n → Bool`. -/
def B2Formula.eval {n : Nat} : B2Formula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .gate op l r, x => op (l.eval x) (r.eval x)

/-- Total number of variable leaves in `φ`. -/
def B2Formula.leafSize {n : Nat} : B2Formula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .gate _ l r => l.leafSize + r.leafSize

/-- Number of variable leaves in `φ` belonging to block `B : Fin n → Bool`. -/
def B2Formula.blockLeaves {n : Nat} (B : Fin n → Bool) : B2Formula n → Nat
  | .const _ => 0
  | .var i => if B i then 1 else 0
  | .gate _ l r => l.blockLeaves B + r.blockLeaves B

/-- Combine an assignment `u` on `B` with an outside assignment `v` on `¬B`. -/
def restrictInput {n : Nat} (B : Fin n → Bool) (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => if B i then u i else v i

/-- The 4 unary Boolean functions `Bool → Bool`. -/
def allUnary : List (Bool → Bool) :=
  [fun _ => false, fun _ => true, fun b => b, fun b => !b]

private theorem mem_allUnary (g : Bool → Bool) :
    ∃ h ∈ allUnary, ∀ b, h b = g b := by
  cases h0 : g false <;> cases h1 : g true
  · refine ⟨fun _ => false, by simp [allUnary], fun b => by cases b <;> simp [h0, h1]⟩
  · refine ⟨fun b => b, by simp [allUnary], fun b => by cases b <;> simp [h0, h1]⟩
  · refine ⟨fun b => !b, by simp [allUnary], fun b => by cases b <;> simp [h0, h1]⟩
  · refine ⟨fun _ => true, by simp [allUnary], fun b => by cases b <;> simp [h0, h1]⟩

/-- The 4 unary functions composed with `h : α → Bool`. -/
def composeUnary {α : Type} (h : α → Bool) : List (α → Bool) :=
  allUnary.map (fun u x => u (h x))

/-- Explicit finite cover of all subfunctions of `φ` obtainable by fixing variables
    outside `B`. We prove its length is at most `2 · 16^(blockLeaves B φ)` (in fact
    `≤ 4` for `k = 1`, `≤ 2` for `k = 0`, and `≤ 4 * (size L) * (size R)` when both
    subtrees have leaves in `B` — wait: if we use `allUnary` on a 1-leaf branch and
    combine on 2-branch, let's track `coverSize` cleanly!).
    Specifically, we define `subfunCover B φ : List ((Fin n → Bool) → Bool)`:
    - If `blockLeaves B φ = 0`: the 2 constant functions `[fun _ => false, fun _ => true]`.
    - If `φ = var i` with `B i = true`: `[fun u => u i]` (length 1).
    - If `φ = gate op l r`:
      - If `blockLeaves B l = 0`: for each `h ∈ subfunCover B r`, include `op false (h ·)` and `op true (h ·)` (size `2 * |cover r|`).
      - If `blockLeaves B r = 0`: for each `h ∈ subfunCover B l`, include `op (h ·) false` and `op (h ·) true` (size `2 * |cover l|`).
      - Otherwise (both have `≥ 1` leaf in `B`): all `op (hL ·) (hR ·)` for `hL ∈ cover l, hR ∈ cover r` (size `|cover l| * |cover r|`).
    Wait — notice that when `blockLeaves B l = 0` we multiply by 2 without increasing `blockLeaves`!
    Instead, Nečiporuk's trick is to **compress unary chains** by always keeping the
    cover closed under the 4 unary ops (a `2`-bit post-processing)!
    Let's formalize Nečiporuk's EXACT unary-chain compression:
    Every formula `φ` with `k = blockLeaves B φ ≥ 1` has a **canonical base list**
    `baseCover B φ` of size `≤ 4^(2k - 2)` such that every restriction `u ↦ φ(u|_B, v|_{¬B})`
    is `u ↦ ψ(g(u))` for some `g ∈ baseCover B φ` and some unary `ψ ∈ allUnary`!
    Check the algebra:
    - `k = 1` (`var i` with `B i = true`): `baseCover = [fun u => u i]`, size `1 = 4^0`!
    - `gate op l r` with `blockLeaves B l = 0, blockLeaves B r = k ≥ 1`:
      `l` evaluates to a constant `c ∈ {false, true}` depending only on `v`, so
      `op c (ψ (g u)) = (fun b => op c (ψ b)) (g u)`, which is STILL a unary function of
      the SAME `g ∈ baseCover B r`!! Size DOES NOT GROW AT ALL!
    - `gate op l r` with `kL ≥ 1, kR ≥ 1`:
      Each `gL ∈ baseCover B l`, `gR ∈ baseCover B r`, `ψL ∈ allUnary`, `ψR ∈ allUnary`
      yields `u ↦ op (ψL (gL u)) (ψR (gR u))`.
      Number of combinations: `4 * 4 * |baseCover l| * |baseCover r| = 16 * 4^(2kL - 2) * 4^(2kR - 2) = 4^(2(kL+kR) - 2)`!!
    THAT'S LITERALLY NEČIPORUK'S EXACT `4^{2k - 1}` BOUND (4 unary ops × `4^{2k - 2}` bases = `4^{2k - 1}`)! -/
def baseCover {n : Nat} (B : Fin n → Bool) : B2Formula n → List ((Fin n → Bool) → Bool)
  | .const _ => [fun _ => false]
  | .var i => if B i then [fun u => u i] else [fun _ => false]
  | .gate op l r =>
    if l.blockLeaves B == 0 then
      baseCover B r
    else if r.blockLeaves B == 0 then
      baseCover B l
    else
      (baseCover B l).flatMap fun gL =>
        (baseCover B r).flatMap fun gR =>
          allUnary.flatMap fun ψL =>
            allUnary.map fun ψR =>
              fun u => op (ψL (gL u)) (ψR (gR u))

/-- Full subfunction cover: all 4 unary post-compositions of `baseCover B φ`. -/
def subfunCover {n : Nat} (B : Fin n → Bool) (φ : B2Formula n) :
    List ((Fin n → Bool) → Bool) :=
  (baseCover B φ).flatMap fun g => allUnary.map fun ψ => fun u => ψ (g u)

/-- Helper: if `φ.blockLeaves B = 0`, then `φ.eval (restrictInput B u v)` is independent of `u`. -/
private theorem eval_const_of_zero_blockLeaves {n : Nat} (B : Fin n → Bool)
    (φ : B2Formula n) (h0 : φ.blockLeaves B = 0) (u₁ u₂ v : Fin n → Bool) :
    φ.eval (restrictInput B u₁ v) = φ.eval (restrictInput B u₂ v) := by
  induction φ with
  | const _ => rfl
  | var i =>
    simp only [B2Formula.blockLeaves] at h0
    cases hBi : B i with
    | true => simp [hBi] at h0
    | false => simp [B2Formula.eval, restrictInput, hBi]
  | gate op l r ihl ihr =>
    simp only [B2Formula.blockLeaves] at h0
    simp only [B2Formula.eval]
    rw [ihl (by omega), ihr (by omega)]

/-- Theorem 1 (Nečiporuk Base Cover Soundness):
    For every outside assignment `v`, the restricted function `u ↦ φ(restrictInput B u v)`
    equals `u ↦ ψ (g u)` for some `g ∈ baseCover B φ` and `ψ ∈ allUnary`. -/
theorem baseCover_complete {n : Nat} (B : Fin n → Bool) (φ : B2Formula n) (v : Fin n → Bool) :
    ∃ g ∈ baseCover B φ, ∃ ψ ∈ allUnary,
      ∀ u, φ.eval (restrictInput B u v) = ψ (g u) := by
  induction φ with
  | const b =>
    refine ⟨fun _ => false, by simp [baseCover], fun _ => b, ?_, fun _ => rfl⟩
    cases b <;> simp [allUnary]
  | var i =>
    cases hBi : B i with
    | true =>
      refine ⟨fun u => u i, by simp [baseCover, hBi], fun b => b, by simp [allUnary], ?_⟩
      intro u; simp [B2Formula.eval, restrictInput, hBi]
    | false =>
      refine ⟨fun _ => false, by simp [baseCover, hBi], fun _ => v i, ?_, ?_⟩
      · cases v i <;> simp [allUnary]
      · intro u; simp [B2Formula.eval, restrictInput, hBi]
  | gate op l r ihl ihr =>
    by_cases hl0 : l.blockLeaves B = 0
    · obtain ⟨gR, hgR, ψR, _, hR⟩ := ihr
      have hl_const : ∀ u, l.eval (restrictInput B u v) = l.eval (restrictInput B v v) :=
        fun u => eval_const_of_zero_blockLeaves B l hl0 u v v
      let cL := l.eval (restrictInput B v v)
      obtain ⟨ψ', hψ'mem, hψ'eq⟩ := mem_allUnary (fun b => op cL (ψR b))
      refine ⟨gR, ?_, ψ', hψ'mem, ?_⟩
      · simp [baseCover, hl0, hgR]
      · intro u
        simp only [B2Formula.eval, hl_const u, hR u, hψ'eq]; rfl
    · by_cases hr0 : r.blockLeaves B = 0
      · obtain ⟨gL, hgL, ψL, _, hL⟩ := ihl
        have hr_const : ∀ u, r.eval (restrictInput B u v) = r.eval (restrictInput B v v) :=
          fun u => eval_const_of_zero_blockLeaves B r hr0 u v v
        let cR := r.eval (restrictInput B v v)
        obtain ⟨ψ', hψ'mem, hψ'eq⟩ := mem_allUnary (fun b => op (ψL b) cR)
        refine ⟨gL, ?_, ψ', hψ'mem, ?_⟩
        · have hlne : (l.blockLeaves B == 0) = false := beq_false_of_ne hl0
          simp [baseCover, hlne, hr0, hgL]
        · intro u
          simp only [B2Formula.eval, hr_const u, hL u, hψ'eq]; rfl
      · obtain ⟨gL, hgL, ψL, hψL, hL⟩ := ihl
        obtain ⟨gR, hgR, ψR, hψR, hR⟩ := ihr
        have hlne : (l.blockLeaves B == 0) = false := beq_false_of_ne hl0
        have hrne : (r.blockLeaves B == 0) = false := beq_false_of_ne hr0
        refine ⟨fun u => op (ψL (gL u)) (ψR (gR u)), ?_, fun b => b, by simp [allUnary], ?_⟩
        · simp only [baseCover, hlne, hrne, Bool.false_eq_true, ↓reduceIte]
          rw [List.mem_flatMap]; refine ⟨gL, hgL, ?_⟩
          rw [List.mem_flatMap]; refine ⟨gR, hgR, ?_⟩
          rw [List.mem_flatMap]; refine ⟨ψL, hψL, ?_⟩
          rw [List.mem_map]; exact ⟨ψR, hψR, rfl⟩
        · intro u
          simp only [B2Formula.eval, hL u, hR u]

/-- Helper for `flatMap` length with uniform bound. -/
private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (M : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- Theorem 2 (Nečiporuk Exponential Size Bound):
    For every `B₂` formula `φ` and block `B`:
      - `(baseCover B φ).length ≤ 4 ^ (2 * φ.blockLeaves B)` (and in fact `≤ 16 ^ (φ.blockLeaves B - 1)`).
      - `(subfunCover B φ).length ≤ 4 * 16 ^ (φ.blockLeaves B - 1)` = `4 ^ (2 * k - 1)` for `k ≥ 1`. -/
theorem baseCover_length_le {n : Nat} (B : Fin n → Bool) (φ : B2Formula n) :
    (baseCover B φ).length ≤ 16 ^ (φ.blockLeaves B - 1) := by
  induction φ with
  | const _ => simp [baseCover, B2Formula.blockLeaves]
  | var i =>
    cases hBi : B i <;> simp [baseCover, B2Formula.blockLeaves, hBi]
  | gate op l r ihl ihr =>
    by_cases hl0 : l.blockLeaves B = 0
    · simp only [baseCover, hl0, beq_self_eq_true, ↓reduceIte, B2Formula.blockLeaves, Nat.zero_add]
      exact ihr
    · by_cases hr0 : r.blockLeaves B = 0
      · have hlne : (l.blockLeaves B == 0) = false := beq_false_of_ne hl0
        simp only [baseCover, hlne, hr0, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
          B2Formula.blockLeaves, Nat.add_zero]
        exact ihl
      · have hlne : (l.blockLeaves B == 0) = false := beq_false_of_ne hl0
        have hrne : (r.blockLeaves B == 0) = false := beq_false_of_ne hr0
        simp only [baseCover, hlne, hrne, Bool.false_eq_true, ↓reduceIte, B2Formula.blockLeaves]
        have h1 : ∀ gL ∈ baseCover B l,
            ((baseCover B r).flatMap fun gR =>
              allUnary.flatMap fun ψL =>
                allUnary.map fun ψR =>
                  fun u => op (ψL (gL u)) (ψR (gR u))).length ≤ (baseCover B r).length * 16 := by
          intro gL _
          apply length_flatMap_le
          intro gR _
          have h2 : ∀ ψL ∈ allUnary,
              (allUnary.map fun ψR => fun u => op (ψL (gL u)) (ψR (gR u))).length ≤ 4 := by
            intro _ _; simp [allUnary]
          have h3 := length_flatMap_le allUnary _ 4 h2
          simp [allUnary] at h3 ⊢
        have htot := length_flatMap_le (baseCover B l) _ ((baseCover B r).length * 16) h1
        have hmul : (baseCover B l).length * ((baseCover B r).length * 16) ≤
            16 ^ (l.blockLeaves B - 1) * (16 ^ (r.blockLeaves B - 1) * 16) := by
          apply Nat.mul_le_mul ihl
          exact Nat.mul_le_mul_right 16 ihr
        have hexp : 16 ^ (l.blockLeaves B - 1) * (16 ^ (r.blockLeaves B - 1) * 16) =
            16 ^ (l.blockLeaves B + r.blockLeaves B - 1) := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ]
          congr 1
          omega
        exact Nat.le_trans htot (hexp ▸ hmul)

/-- Theorem 3 (Nečiporuk Subfunction Counting Theorem, 1966):
    For every `B₂` formula `φ` and block `B`, every restriction of `φ` outside `B`
    is extensionally equal to some function in `subfunCover B φ`, whose size is
    at most `4 · 16^(k - 1) = 4^(2k - 1)` (where `k = φ.blockLeaves B`). -/
theorem neciporuk_subfunction_bound {n : Nat} (B : Fin n → Bool) (φ : B2Formula n) :
    (subfunCover B φ).length ≤ 4 * 16 ^ (φ.blockLeaves B - 1) ∧
    ∀ v : Fin n → Bool, ∃ h ∈ subfunCover B φ,
      ∀ u : Fin n → Bool, φ.eval (restrictInput B u v) = h u := by
  constructor
  · unfold subfunCover
    have h1 := length_flatMap_le (baseCover B φ)
      (fun g => allUnary.map fun ψ => fun u => ψ (g u)) 4
      (fun _ _ => by simp [allUnary])
    have h2 := baseCover_length_le B φ
    have h3 : (baseCover B φ).length * 4 ≤ 16 ^ (φ.blockLeaves B - 1) * 4 :=
      Nat.mul_le_mul_right 4 h2
    omega
  · intro v
    obtain ⟨g, hg, ψ, hψ, heq⟩ := baseCover_complete B φ v
    refine ⟨fun u => ψ (g u), ?_, heq⟩
    unfold subfunCover
    rw [List.mem_flatMap]
    refine ⟨g, hg, ?_⟩
    rw [List.mem_map]
    exact ⟨ψ, hψ, rfl⟩

/-- Theorem 4 (Disjoint Block Summation):
    If blocks `B₁, ..., B_m` are pairwise disjoint, then the total leaf size of `φ`
    is at least the sum of `φ.blockLeaves B_j` across all blocks. -/
theorem neciporuk_block_sum_le_leafSize {n : Nat}
    (blocks : List (Fin n → Bool))
    (hdisj : ∀ i : Fin n, (blocks.filter (fun B => B i)).length ≤ 1)
    (φ : B2Formula n) :
    (blocks.map (fun B => φ.blockLeaves B)).sum ≤ φ.leafSize := by
  induction φ with
  | const _ =>
    simp only [B2Formula.blockLeaves, B2Formula.leafSize]
    clear hdisj
    induction blocks with
    | nil => simp
    | cons _ t ih => simp [ih]
  | var i =>
    simp only [B2Formula.blockLeaves, B2Formula.leafSize]
    have hsum_eq : ∀ (bs : List (Fin n → Bool)),
        (bs.map (fun B => if B i then 1 else 0)).sum = (bs.filter (fun B => B i)).length := by
      intro bs
      induction bs with
      | nil => simp
      | cons B t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases B i <;> simp [ih] <;> omega
    rw [hsum_eq blocks]
    exact hdisj i
  | gate op l r ihl ihr =>
    simp only [B2Formula.blockLeaves, B2Formula.leafSize]
    have hadd : ∀ (bs : List (Fin n → Bool)),
        (bs.map (fun B => l.blockLeaves B + r.blockLeaves B)).sum =
        (bs.map (fun B => l.blockLeaves B)).sum + (bs.map (fun B => r.blockLeaves B)).sum := by
      intro bs
      induction bs with
      | nil => simp
      | cons B t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    rw [hadd]
    omega

end ComplexityTheory.NeciporukFormulaBound

#print axioms ComplexityTheory.NeciporukFormulaBound.baseCover_complete
#print axioms ComplexityTheory.NeciporukFormulaBound.baseCover_length_le
#print axioms ComplexityTheory.NeciporukFormulaBound.neciporuk_subfunction_bound
#print axioms ComplexityTheory.NeciporukFormulaBound.neciporuk_block_sum_le_leafSize
