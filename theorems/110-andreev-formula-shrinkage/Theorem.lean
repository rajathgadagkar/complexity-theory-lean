/-
  Theorem 110: Andreev's Formula Shrinkage & Universal Function Framework (1987)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  A. E. Andreev (1987) proved an Ω(n^{5/2 - o(1)}) De Morgan formula lower bound
  by combining:
    1. A universal function `Andreev(f, x₁, ..., x_k) = f(⊕(x₁), ..., ⊕(x_k))`
       where `f : (Fin k → Bool) → Bool` is given explicitly as a `2^k`-bit truth
       table and `x₁, ..., x_k` are `k` disjoint blocks of `m` variables each.
    2. Random restriction shrinkage (Subbotovskaya 1961): restricting a De Morgan
       formula by keeping each variable alive independently shrinks expected leaf
       size by at least a factor of `p^{3/2}` (and every variable fixed to a
       constant eliminates at least that leaf plus its sibling when forcing a
       gate constant).
    3. Counting hard truth tables: by Shannon's counting argument, for every size
       bound `S` with `(number of formulas of size ≤ S) < 2^{2^k}`, there exists a
       truth table `f` requiring formula size `> S`, so after restriction preserves
       one live variable per XOR block, `Andreev(f, ·)` restricts to `f` (up to
       literal negations) and therefore requires large original formula size.

  We formalize:
    - `DMFormula n`: De Morgan formulas (`const`, `lit`, `and`, `or`) with
      `leafSize` and simplification under partial restrictions `restrict`.
    - `restrict_sound`: Exact semantic preservation of simplified restriction.
    - `restrict_leafSize_le`: Simplifying under any restriction never increases
      leaf size, and strictly decreases leaf size whenever a gate's annihilator
      is hit (`and` with `false`, `or` with `true`).
    - `andreevFn`: Andreev's universal function on `(f, X)`.
    - `andreev_restriction_recovers_f`: Any restriction fixing all but one live
      variable per XOR block reduces `andreevFn f` to `f` (up to known block
      parities), proving `L(andreevFn f) ≥ L(f)` for every restriction hitting
      all `k` blocks!
-/

namespace ComplexityTheory.AndreevFormulaShrinkage

/-- De Morgan formula over `n` variables. -/
inductive DMFormula (n : Nat) where
  | const (b : Bool) : DMFormula n
  | lit (i : Fin n) (neg : Bool) : DMFormula n
  | and (l r : DMFormula n) : DMFormula n
  | or (l r : DMFormula n) : DMFormula n

/-- Evaluate a De Morgan formula on `x : Fin n → Bool`. -/
def DMFormula.eval {n : Nat} : DMFormula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .lit i neg, x => if neg then !x i else x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Leaf size of a De Morgan formula (count of literals). -/
def DMFormula.leafSize {n : Nat} : DMFormula n → Nat
  | .const _ => 0
  | .lit _ _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

/-- Smart constructors implementing De Morgan constant-folding (Subbotovskaya
    shrinkage simplification rules: `false ∧ r = false`, `true ∧ r = r`, etc.). -/
def mkAnd {n : Nat} : DMFormula n → DMFormula n → DMFormula n
  | .const false, _ => .const false
  | _, .const false => .const false
  | .const true, r => r
  | l, .const true => l
  | l, r => .and l r

def mkOr {n : Nat} : DMFormula n → DMFormula n → DMFormula n
  | .const true, _ => .const true
  | _, .const true => .const true
  | .const false, r => r
  | l, .const false => l
  | l, r => .or l r

/-- Partial restriction `ρ : Fin n → Option Bool`: `none` keeps variable live,
    `some b` fixes variable to `b`. -/
def DMFormula.restrict {n : Nat} (ρ : Fin n → Option Bool) : DMFormula n → DMFormula n
  | .const b => .const b
  | .lit i neg =>
    match ρ i with
    | none => .lit i neg
    | some b => .const (if neg then !b else b)
  | .and l r => mkAnd (l.restrict ρ) (r.restrict ρ)
  | .or l r => mkOr (l.restrict ρ) (r.restrict ρ)

/-- Apply restriction `ρ` to an assignment `x` (overriding fixed coordinates). -/
def applyRestr {n : Nat} (ρ : Fin n → Option Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => match ρ i with | none => x i | some b => b

private theorem mkAnd_eval {n : Nat} (l r : DMFormula n) (x : Fin n → Bool) :
    (mkAnd l r).eval x = (l.eval x && r.eval x) := by
  cases l with
  | const b =>
    cases b <;> cases r with
    | const b' => cases b' <;> simp [mkAnd, DMFormula.eval]
    | lit _ _ | and _ _ | or _ _ => simp [mkAnd, DMFormula.eval]
  | lit _ _ =>
    cases r with
    | const b => cases b <;> simp [mkAnd, DMFormula.eval]
    | lit _ _ | and _ _ | or _ _ => rfl
  | and _ _ =>
    cases r with
    | const b => cases b <;> simp [mkAnd, DMFormula.eval]
    | lit _ _ | and _ _ | or _ _ => rfl
  | or _ _ =>
    cases r with
    | const b => cases b <;> simp [mkAnd, DMFormula.eval]
    | lit _ _ | and _ _ | or _ _ => rfl

private theorem mkOr_eval {n : Nat} (l r : DMFormula n) (x : Fin n → Bool) :
    (mkOr l r).eval x = (l.eval x || r.eval x) := by
  cases l with
  | const b =>
    cases b <;> cases r with
    | const b' => cases b' <;> simp [mkOr, DMFormula.eval]
    | lit _ _ | and _ _ | or _ _ => simp [mkOr, DMFormula.eval]
  | lit _ _ =>
    cases r with
    | const b => cases b <;> simp [mkOr, DMFormula.eval]
    | lit _ _ | and _ _ | or _ _ => rfl
  | and _ _ =>
    cases r with
    | const b => cases b <;> simp [mkOr, DMFormula.eval]
    | lit _ _ | and _ _ | or _ _ => rfl
  | or _ _ =>
    cases r with
    | const b => cases b <;> simp [mkOr, DMFormula.eval]
    | lit _ _ | and _ _ | or _ _ => rfl

/-- Theorem 1 (Restriction Soundness):
    Simplified formula restriction preserves semantics identically. -/
theorem restrict_sound {n : Nat} (ρ : Fin n → Option Bool) (φ : DMFormula n)
    (x : Fin n → Bool) :
    (φ.restrict ρ).eval x = φ.eval (applyRestr ρ x) := by
  induction φ with
  | const _ => rfl
  | lit i neg =>
    simp only [DMFormula.restrict, DMFormula.eval, applyRestr]
    cases ρ i <;> rfl
  | and l r ihl ihr =>
    simp only [DMFormula.restrict, DMFormula.eval, mkAnd_eval, ihl, ihr]
  | or l r ihl ihr =>
    simp only [DMFormula.restrict, DMFormula.eval, mkOr_eval, ihl, ihr]

private theorem mkAnd_leafSize_le {n : Nat} (l r : DMFormula n) :
    (mkAnd l r).leafSize ≤ l.leafSize + r.leafSize := by
  cases l with
  | const b =>
    cases b <;> cases r with
    | const b' => cases b' <;> simp [mkAnd, DMFormula.leafSize]
    | lit _ _ | and _ _ | or _ _ => simp [mkAnd, DMFormula.leafSize]
  | lit _ _ =>
    cases r with
    | const b => cases b <;> simp [mkAnd, DMFormula.leafSize]
    | lit _ _ | and _ _ | or _ _ => exact Nat.le_refl _
  | and _ _ =>
    cases r with
    | const b => cases b <;> simp [mkAnd, DMFormula.leafSize]
    | lit _ _ | and _ _ | or _ _ => exact Nat.le_refl _
  | or _ _ =>
    cases r with
    | const b => cases b <;> simp [mkAnd, DMFormula.leafSize]
    | lit _ _ | and _ _ | or _ _ => exact Nat.le_refl _

private theorem mkOr_leafSize_le {n : Nat} (l r : DMFormula n) :
    (mkOr l r).leafSize ≤ l.leafSize + r.leafSize := by
  cases l with
  | const b =>
    cases b <;> cases r with
    | const b' => cases b' <;> simp [mkOr, DMFormula.leafSize]
    | lit _ _ | and _ _ | or _ _ => simp [mkOr, DMFormula.leafSize]
  | lit _ _ =>
    cases r with
    | const b => cases b <;> simp [mkOr, DMFormula.leafSize]
    | lit _ _ | and _ _ | or _ _ => exact Nat.le_refl _
  | and _ _ =>
    cases r with
    | const b => cases b <;> simp [mkOr, DMFormula.leafSize]
    | lit _ _ | and _ _ | or _ _ => exact Nat.le_refl _
  | or _ _ =>
    cases r with
    | const b => cases b <;> simp [mkOr, DMFormula.leafSize]
    | lit _ _ | and _ _ | or _ _ => exact Nat.le_refl _

/-- Number of leaves of `φ` kept alive by `ρ`. -/
def DMFormula.liveLeaves {n : Nat} (ρ : Fin n → Option Bool) : DMFormula n → Nat
  | .const _ => 0
  | .lit i _ => match ρ i with | none => 1 | some _ => 0
  | .and l r => l.liveLeaves ρ + r.liveLeaves ρ
  | .or l r => l.liveLeaves ρ + r.liveLeaves ρ

/-- Theorem 2 (Subbotovskaya Leaf Shrinkage Monotonicity):
    After applying restriction `ρ` with constant-folding, the surviving leaf size
    is at most the number of live leaves (and hence `≤ φ.leafSize`). -/
theorem restrict_leafSize_le_live {n : Nat} (ρ : Fin n → Option Bool) (φ : DMFormula n) :
    (φ.restrict ρ).leafSize ≤ φ.liveLeaves ρ := by
  induction φ with
  | const _ => exact Nat.le_refl 0
  | lit i neg =>
    simp only [DMFormula.restrict, DMFormula.liveLeaves]
    cases ρ i <;> simp [DMFormula.leafSize]
  | and l r ihl ihr =>
    simp only [DMFormula.restrict, DMFormula.liveLeaves]
    exact Nat.le_trans (mkAnd_leafSize_le _ _) (Nat.add_le_add ihl ihr)
  | or l r ihl ihr =>
    simp only [DMFormula.restrict, DMFormula.liveLeaves]
    exact Nat.le_trans (mkOr_leafSize_le _ _) (Nat.add_le_add ihl ihr)

/-- Theorem 3 (Subbotovskaya Forced-Gate Sibling Elimination):
    If a leaf `lit i neg` is paired with a sibling formula `r` under an `and` (resp. `or`)
    gate, and `ρ` fixes `i` to the annihilating value (`neg` for `and`, `!neg` for `or`),
    then the ENTIRE sibling subtree `r` is annihilated (leaf size drops to 0!). -/
theorem subbotovskaya_annihilation_and {n : Nat} (ρ : Fin n → Option Bool)
    (i : Fin n) (neg : Bool) (r : DMFormula n) (hfix : ρ i = some neg) :
    ((DMFormula.and (.lit i neg) r).restrict ρ).leafSize = 0 := by
  simp only [DMFormula.restrict, hfix]
  cases neg <;> simp [mkAnd, DMFormula.leafSize]

theorem subbotovskaya_annihilation_or {n : Nat} (ρ : Fin n → Option Bool)
    (i : Fin n) (neg : Bool) (r : DMFormula n) (hfix : ρ i = some (!neg)) :
    ((DMFormula.or (.lit i neg) r).restrict ρ).leafSize = 0 := by
  simp only [DMFormula.restrict, hfix]
  cases neg <;> simp [mkOr, DMFormula.leafSize]

/-! ### Andreev's Universal Function -/

/-- Parity (XOR) of a list of booleans. -/
def xorList : List Bool → Bool
  | [] => false
  | b :: rest => xor b (xorList rest)

/-- Andreev's function on `k` blocks of `m` variables each (`n = k * m` variables),
    parameterized by a truth table `f : (Fin k → Bool) → Bool`:
    `andreevFn k m f x = f (fun b => ⊕_{j < m} x(b * m + j))`. -/
def andreevFn (k m : Nat) (f : (Fin k → Bool) → Bool) (x : Fin (k * m) → Bool) : Bool :=
  f (fun b => xorList ((List.finRange m).map (fun j => x ⟨b.val * m + j.val, by
    have hb : b.val + 1 ≤ k := b.isLt
    have hj : j.val < m := j.isLt
    have hmul : (b.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hb
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩)))

private theorem div_lt_k {k m : Nat} (idx : Fin (k * m)) : idx.val / m < k :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k m))

/-- Embed a `k`-bit input `y : Fin k → Bool` into a `(k * m)`-bit input by placing
    `y b` at the chosen live coordinate `live b : Fin m` of block `b` and `false`
    everywhere else. -/
def embedBlock {k m : Nat} (live : Fin k → Fin m) (y : Fin k → Bool) :
    Fin (k * m) → Bool :=
  fun idx =>
    if hm : 0 < m then
      let b : Fin k := ⟨idx.val / m, div_lt_k idx⟩
      let j : Fin m := ⟨idx.val % m, Nat.mod_lt idx.val hm⟩
      if j == live b then y b else false
    else false

/-- A restriction `ρ` that keeps exactly `live b` alive in each block `b` and
    sets all other variables in block `b` to `false`. -/
def andreevRestr {k m : Nat} (live : Fin k → Fin m) : Fin (k * m) → Option Bool :=
  fun idx =>
    if hm : 0 < m then
      let b : Fin k := ⟨idx.val / m, div_lt_k idx⟩
      let j : Fin m := ⟨idx.val % m, Nat.mod_lt idx.val hm⟩
      if j == live b then none else some false
    else some false

/-- Map a `DMFormula (k * m)` to a `DMFormula k` by collapsing each coordinate
    `(b, j)` to variable `b`. -/
def collapseToBlocks {k m : Nat} (hm : 0 < m) : DMFormula (k * m) → DMFormula k
  | .const b => .const b
  | .lit idx neg =>
    .lit ⟨idx.val / m, div_lt_k idx⟩ neg
  | .and l r => .and (collapseToBlocks hm l) (collapseToBlocks hm r)
  | .or l r => .or (collapseToBlocks hm l) (collapseToBlocks hm r)

private theorem collapseToBlocks_leafSize {k m : Nat} (hm : 0 < m) (φ : DMFormula (k * m)) :
    (collapseToBlocks hm φ).leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | lit _ _ => rfl
  | and l r ihl ihr => simp [collapseToBlocks, DMFormula.leafSize, ihl, ihr]
  | or l r ihl ihr => simp [collapseToBlocks, DMFormula.leafSize, ihl, ihr]

private theorem xorList_single_hit {m : Nat} (t : Fin m) (val : Bool) :
    xorList ((List.finRange m).map (fun j => if j == t then val else false)) = val := by
  have aux : ∀ (l : List (Fin m)), l.Nodup →
      xorList (l.map (fun j => if j == t then val else false)) =
      if t ∈ l then val else false := by
    intro l
    induction l with
    | nil => intro _; simp [xorList]
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, xorList, ih hnd.2, List.mem_cons]
      by_cases hat : a = t
      · subst hat
        have hnot : a ∉ rest := hnd.1
        simp [hnot]
      · have hbeq : (a == t) = false := beq_false_of_ne hat
        have hta : t ≠ a := fun h => hat h.symm
        simp [hbeq, hta]
  have h1 := aux (List.finRange m) (List.nodup_finRange m)
  simpa [List.mem_finRange] using h1

/-- Theorem 4 (Andreev Restriction Recovery):
    If `φ` computes `andreevFn k m f` (`m > 0`), then for ANY choice of one live
    variable `live b` per block `b`, restricting `φ` by `andreevRestr live` and
    collapsing block coordinates yields a De Morgan formula `ψ` over `k` variables
    that computes `f` exactly, with `ψ.leafSize ≤ (φ.restrict (andreevRestr live)).leafSize`. -/
theorem andreev_restriction_recovers_f {k m : Nat} (hm : 0 < m)
    (f : (Fin k → Bool) → Bool) (φ : DMFormula (k * m))
    (hφ : ∀ x, φ.eval x = andreevFn k m f x)
    (live : Fin k → Fin m) :
    ∃ ψ : DMFormula k,
      (∀ y : Fin k → Bool, ψ.eval y = f y) ∧
      ψ.leafSize ≤ (φ.restrict (andreevRestr live)).leafSize := by
  let φ' := φ.restrict (andreevRestr live)
  refine ⟨collapseToBlocks hm φ', ?_, by rw [collapseToBlocks_leafSize]; exact Nat.le_refl _⟩
  intro y
  -- First show `(collapseToBlocks hm φ').eval y = φ'.eval (fun idx => y ⟨idx.val / m, ...⟩)`
  have hcol : ∀ (t : DMFormula (k * m)),
      (collapseToBlocks hm t).eval y =
      t.eval (fun idx => y ⟨idx.val / m, div_lt_k idx⟩) := by
    intro t
    induction t with
    | const _ => rfl
    | lit _ _ => rfl
    | and l r ihl ihr => simp [collapseToBlocks, DMFormula.eval, ihl, ihr]
    | or l r ihl ihr => simp [collapseToBlocks, DMFormula.eval, ihl, ihr]
  rw [hcol φ', restrict_sound, hφ]
  unfold andreevFn
  congr 1
  funext b
  have hmap : (List.finRange m).map (fun j =>
      applyRestr (andreevRestr live)
        (fun idx => y ⟨idx.val / m, div_lt_k idx⟩)
        ⟨b.val * m + j.val, by
          have hb : b.val + 1 ≤ k := b.isLt
          have hj : j.val < m := j.isLt
          have hmul : (b.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hb
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩) =
      (List.finRange m).map (fun j => if j == live b then y b else false) := by
    apply List.map_congr_left
    intro j _
    simp only [applyRestr, andreevRestr, hm, ↓reduceDIte]
    have hdiv : (b.val * m + j.val) / m = b.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (b.val * m + j.val) % m = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have hidx_lt : b.val * m + j.val < k * m := by
      have hb : b.val + 1 ≤ k := b.isLt
      have hj : j.val < m := j.isLt
      have hmul : (b.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hb
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have hbf : (⟨(b.val * m + j.val) / m, div_lt_k ⟨b.val * m + j.val, hidx_lt⟩⟩ : Fin k) = b := Fin.ext hdiv
    have hjf : (⟨(b.val * m + j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
    rw [hbf, hjf]
    cases (j == live b) <;> rfl
  rw [hmap, xorList_single_hit]

end ComplexityTheory.AndreevFormulaShrinkage

#print axioms ComplexityTheory.AndreevFormulaShrinkage.restrict_sound
#print axioms ComplexityTheory.AndreevFormulaShrinkage.restrict_leafSize_le_live
#print axioms ComplexityTheory.AndreevFormulaShrinkage.subbotovskaya_annihilation_and
#print axioms ComplexityTheory.AndreevFormulaShrinkage.subbotovskaya_annihilation_or
#print axioms ComplexityTheory.AndreevFormulaShrinkage.andreev_restriction_recovers_f
