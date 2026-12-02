/-!
# Spira's Formula Depth Balancing Theorem

Author of the original theorem:
  - Philip M. Spira (1971), "On Time-Hardware Complexity Tradeoffs for Boolean
    Functions", Proceedings of the 4th Hawaii International Symposium on System
    Sciences, 525–527.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1971, **Philip M. Spira** proved a foundational theorem in circuit complexity:
every Boolean formula $F$ of leaf-size $L$ (no matter how deeply unbalanced or skewed)
can be transformed into an **equivalent** De Morgan formula $F'$ of depth
$$D(F') \le O(\log_2 L)$$
(specifically, $D(F') \le 3 \log_{3/2} L + O(1)$, proved here cleanly in exact `Nat`
arithmetic via the exponential capacity sequence `spiraCap 0 = 2`,
`spiraCap (k + 1) = (3 * spiraCap k) / 2`: $L(F) \le \mathrm{spiraCap}(k) \implies
\exists F' \equiv F,\; \mathrm{depth}(F') \le 3k + 2$).
Consequently, **polynomial-size Boolean formulas characterize $\mathbf{NC}^1$**!

We formalize Spira's complete recursive tree-separator algorithm and correctness proof
**100% constructively** (zero `Classical.choice`):

1. **De Morgan Formulas (`Formula`)**:
   `var (i : Nat)`, `const (b : Bool)`, `not (F)`, `and (F₁ F₂)`, `or (F₁ F₂)`, with
   `size` (number of leaves) and `depth`.

2. **Spira's Heavy-Subtree Separator (`findSep`)**:
   Given any formula `F` with `limit < F.size`, walking down from the root along the
   heavier child at each binary gate finds a subformula `G` (represented by a 1-hole
   context `Ctx`) such that:
   - `G.size ≤ limit`, and
   - `limit + 1 ≤ 2 * G.size` (since `G` is the heavier child of a node of size `> limit`),
   so for `limit = spiraCap k` and `F.size ≤ (3 * spiraCap k) / 2`, BOTH `G` and the
   remaining context `C` with a constant leaf have size `≤ spiraCap k`!

3. **Exact Semantic Decomposition (`ctx_eval_mux`, `muxFormula_eval`)**:
   Replacing the separated subformula `G` with `const true` or `const false` inside `Ctx`
   gives the Shannon-style multiplexer identity:
   `eval F x = if eval G x then eval (Ctx.fill (const true)) x else eval (Ctx.fill (const false)) x`,
   computable as `(G ∧ C_T) ∨ (¬G ∧ C_F)` with depth `≤ 3 + max G.depth (max C_T.depth C_F.depth)`.

4. **Spira's Logarithmic Depth Theorem (`spira_depth_balancing`)**:
   For every `k : Nat` and every De Morgan formula `F` with `F.size ≤ spiraCap k`,
   there exists an equivalent De Morgan formula `F'` of depth at most `3 * k + 2`.
-/

namespace ComplexityTheory.SpiraBalancing

/-! ## Section 1: De Morgan Formulas & 1-Hole Contexts -/

inductive Formula where
  | const (b : Bool)
  | var (i : Nat)
  | not (sub : Formula)
  | and (l r : Formula)
  | or (l r : Formula)
  deriving Repr

def Formula.eval (F : Formula) (x : Nat → Bool) : Bool :=
  match F with
  | .const b => b
  | .var i => x i
  | .not sub => !(sub.eval x)
  | .and l r => l.eval x && r.eval x
  | .or l r => l.eval x || r.eval x

def Formula.size : Formula → Nat
  | .const _ => 1
  | .var _ => 1
  | .not sub => sub.size
  | .and l r => l.size + r.size
  | .or l r => l.size + r.size

def Formula.depth : Formula → Nat
  | .const _ => 0
  | .var _ => 0
  | .not sub => sub.depth + 1
  | .and l r => max l.depth r.depth + 1
  | .or l r => max l.depth r.depth + 1

theorem Formula.size_pos (F : Formula) : 1 ≤ F.size := by
  induction F with
  | const _ => simp [Formula.size]
  | var _ => simp [Formula.size]
  | not _ ih => exact ih
  | and _ _ ihl ihr => simp [Formula.size]; omega
  | or _ _ ihl ihr => simp [Formula.size]; omega

/-- A 1-hole formula context `Ctx` representing a formula with a single placeholder hole. -/
inductive Ctx where
  | hole
  | not (c : Ctx)
  | andL (c : Ctx) (r : Formula)
  | andR (l : Formula) (c : Ctx)
  | orL (c : Ctx) (r : Formula)
  | orR (l : Formula) (c : Ctx)
  deriving Repr

def Ctx.fill (C : Ctx) (G : Formula) : Formula :=
  match C with
  | .hole => G
  | .not c => .not (c.fill G)
  | .andL c r => .and (c.fill G) r
  | .andR l c => .and l (c.fill G)
  | .orL c r => .or (c.fill G) r
  | .orR l c => .or l (c.fill G)

/-- Size of `Ctx` (number of leaves outside the hole). -/
def Ctx.size : Ctx → Nat
  | .hole => 0
  | .not c => c.size
  | .andL c r => c.size + r.size
  | .andR l c => l.size + c.size
  | .orL c r => c.size + r.size
  | .orR l c => l.size + c.size

theorem Ctx.fill_size (C : Ctx) (G : Formula) :
    (C.fill G).size = C.size + G.size := by
  induction C with
  | hole => simp [Ctx.fill, Ctx.size]
  | not c ih => simp [Ctx.fill, Ctx.size, Formula.size, ih]
  | andL c r ih => simp [Ctx.fill, Ctx.size, Formula.size, ih]; omega
  | andR l c ih => simp [Ctx.fill, Ctx.size, Formula.size, ih]; omega
  | orL c r ih => simp [Ctx.fill, Ctx.size, Formula.size, ih]; omega
  | orR l c ih => simp [Ctx.fill, Ctx.size, Formula.size, ih]; omega

/-- **Semantic Multiplexer Decomposition (`ctx_eval_mux`)**:
    For ANY 1-hole context `C` and subformula `G`,
    `(C.fill G).eval x = if G.eval x then (C.fill (.const true)).eval x else (C.fill (.const false)).eval x`! -/
theorem ctx_eval_mux (C : Ctx) (G : Formula) (x : Nat → Bool) :
    (C.fill G).eval x =
      if G.eval x then (C.fill (.const true)).eval x else (C.fill (.const false)).eval x := by
  induction C with
  | hole => cases hG : G.eval x <;> simp [Ctx.fill, hG, Formula.eval]
  | not c ih =>
    simp only [Ctx.fill, Formula.eval, ih]
    cases G.eval x <;> rfl
  | andL c r ih =>
    simp only [Ctx.fill, Formula.eval, ih]
    cases G.eval x <;> rfl
  | andR l c ih =>
    simp only [Ctx.fill, Formula.eval, ih]
    cases G.eval x <;> rfl
  | orL c r ih =>
    simp only [Ctx.fill, Formula.eval, ih]
    cases G.eval x <;> rfl
  | orR l c ih =>
    simp only [Ctx.fill, Formula.eval, ih]
    cases G.eval x <;> rfl

/-- Combine `G`, `C_true`, and `C_false` into `(G ∧ C_true) ∨ (¬G ∧ C_false)`. -/
def muxFormula (G cTrue cFalse : Formula) : Formula :=
  .or (.and G cTrue) (.and (.not G) cFalse)

theorem muxFormula_eval (C : Ctx) (G : Formula) (x : Nat → Bool) :
    (muxFormula G (C.fill (.const true)) (C.fill (.const false))).eval x = (C.fill G).eval x := by
  rw [ctx_eval_mux C G x]
  simp only [muxFormula, Formula.eval]
  cases G.eval x <;> simp

theorem muxFormula_depth (G cTrue cFalse : Formula) :
    (muxFormula G cTrue cFalse).depth ≤ 3 + max G.depth (max cTrue.depth cFalse.depth) := by
  simp only [muxFormula, Formula.depth]
  omega

/-! ## Section 2: Spira's Tree Separator (`findSep`) -/

/-- Walk down the heavier child until finding a subformula `G` with `G.size ≤ limit`. -/
def findSep (limit : Nat) : Formula → Ctx × Formula
  | .const b => (.hole, .const b)
  | .var i => (.hole, .var i)
  | .not sub =>
    if sub.size ≤ limit then (.not .hole, sub)
    else
      let (c, g) := findSep limit sub
      (.not c, g)
  | .and l r =>
    if r.size ≤ l.size then
      if l.size ≤ limit then (.andL .hole r, l)
      else
        let (c, g) := findSep limit l
        (.andL c r, g)
    else
      if r.size ≤ limit then (.andR l .hole, r)
      else
        let (c, g) := findSep limit r
        (.andR l c, g)
  | .or l r =>
    if r.size ≤ l.size then
      if l.size ≤ limit then (.orL .hole r, l)
      else
        let (c, g) := findSep limit l
        (.orL c r, g)
    else
      if r.size ≤ limit then (.orR l .hole, r)
      else
        let (c, g) := findSep limit r
        (.orR l c, g)

theorem findSep_fill (limit : Nat) (F : Formula) :
    (findSep limit F).1.fill (findSep limit F).2 = F := by
  induction F with
  | const b => rfl
  | var i => rfl
  | not sub ih =>
    simp only [findSep]
    split
    · rfl
    · simp only [Ctx.fill]; congr 1
  | and l r ihl ihr =>
    simp only [findSep]
    split <;> split
    · rfl
    · simp only [Ctx.fill]; congr 1
    · rfl
    · simp only [Ctx.fill]; congr 1
  | or l r ihl ihr =>
    simp only [findSep]
    split <;> split
    · rfl
    · simp only [Ctx.fill]; congr 1
    · rfl
    · simp only [Ctx.fill]; congr 1

/-- **Spira's Separator Size Guarantee (`findSep_bounds`)**:
    For any formula `F` with `limit < F.size`, `(C, G) = findSep limit F` satisfies:
    1. `G.size ≤ limit`, and
    2. `limit + 1 ≤ 2 * G.size` (since `G` is the heavier child of a node of size `> limit`)! -/
theorem findSep_bounds (limit : Nat) (F : Formula) (hF : limit < F.size) (hlim : 1 ≤ limit) :
    (findSep limit F).2.size ≤ limit ∧ limit + 1 ≤ 2 * (findSep limit F).2.size := by
  induction F with
  | const _ => simp [Formula.size] at hF; omega
  | var _ => simp [Formula.size] at hF; omega
  | not sub ih =>
    simp only [findSep]
    split
    · rename_i hsub
      simp only [Formula.size] at hF
      omega
    · exact ih (by simpa [Formula.size] using hF)
  | and l r ihl ihr =>
    simp only [findSep]
    split
    · rename_i hrl
      split
      · rename_i hl
        simp only [Formula.size] at hF
        exact ⟨hl, by dsimp; omega⟩
      · rename_i hlnot
        exact ihl (by omega)
    · rename_i hlr
      split
      · rename_i hr
        simp only [Formula.size] at hF
        exact ⟨hr, by dsimp; omega⟩
      · rename_i hrnot
        exact ihr (by omega)
  | or l r ihl ihr =>
    simp only [findSep]
    split
    · rename_i hrl
      split
      · rename_i hl
        simp only [Formula.size] at hF
        exact ⟨hl, by dsimp; omega⟩
      · rename_i hlnot
        exact ihl (by omega)
    · rename_i hlr
      split
      · rename_i hr
        simp only [Formula.size] at hF
        exact ⟨hr, by dsimp; omega⟩
      · rename_i hrnot
        exact ihr (by omega)

/-! ## Section 3: Spira's $O(\log L)$ Depth Balancing Theorem -/

/-- Exponential capacity sequence: `spiraCap 0 = 2`, `spiraCap (k + 1) = (3 * spiraCap k) / 2`
    (`2, 3, 4, 6, 9, 13, 19, 28, ...` — grows as `≈ 2 * (3/2)^k`). -/
def spiraCap : Nat → Nat
  | 0 => 2
  | k + 1 => (3 * spiraCap k) / 2

theorem spiraCap_ge_two (k : Nat) : 2 ≤ spiraCap k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [spiraCap]; omega

/-- Push negation down one level via De Morgan's laws. -/
def Formula.negate : Formula → Formula
  | .const b => .const (!b)
  | .var i => .not (.var i)
  | .not sub => sub
  | .and l r => .or l.negate r.negate
  | .or l r => .and l.negate r.negate

theorem Formula.negate_eval (F : Formula) (x : Nat → Bool) :
    F.negate.eval x = !(F.eval x) := by
  induction F with
  | const b => rfl
  | var i => rfl
  | not sub _ => simp [Formula.negate, Formula.eval]
  | and l r ihl ihr => simp [Formula.negate, Formula.eval, ihl, ihr]
  | or l r ihl ihr => simp [Formula.negate, Formula.eval, ihl, ihr]

theorem Formula.negate_depth_le (F : Formula) :
    F.negate.depth ≤ F.depth + 1 := by
  induction F with
  | const _ => simp [Formula.negate, Formula.depth]
  | var _ => simp [Formula.negate, Formula.depth]
  | not _ _ => simp [Formula.negate, Formula.depth]; omega
  | and l r ihl ihr => simp only [Formula.negate, Formula.depth]; omega
  | or l r ihl ihr => simp only [Formula.negate, Formula.depth]; omega

theorem Formula.negate_negate_depth_le (F : Formula) :
    F.negate.negate.depth ≤ F.depth := by
  induction F with
  | const _ => simp [Formula.negate, Formula.depth]
  | var _ => simp [Formula.negate, Formula.depth]
  | not sub _ =>
    simp only [Formula.negate, Formula.depth]
    exact sub.negate_depth_le
  | and l r ihl ihr => simp only [Formula.negate, Formula.depth] at *; omega
  | or l r ihl ihr => simp only [Formula.negate, Formula.depth] at *; omega

theorem base_size_le_two (F0 : Formula) :
    F0.size ≤ 2 →
      ∃ F' : Formula, (∀ x, F'.eval x = F0.eval x) ∧ F'.depth ≤ 2 ∧
        (F0.size = 1 → F'.depth ≤ 1 ∧ F'.negate.depth ≤ 1) ∧
        (F'.negate.depth ≤ 2) := by
  induction F0 with
  | const b =>
    intro _
    exact ⟨.const b, fun _ => rfl, by simp [Formula.depth],
      fun _ => ⟨by simp [Formula.depth], by simp [Formula.negate, Formula.depth]⟩,
      by simp [Formula.negate, Formula.depth]⟩
  | var i =>
    intro _
    exact ⟨.var i, fun _ => rfl, by simp [Formula.depth],
      fun _ => ⟨by simp [Formula.depth], by simp [Formula.negate, Formula.depth]⟩,
      by simp [Formula.negate, Formula.depth]⟩
  | not sub ihs =>
    intro hs
    simp only [Formula.size] at hs
    obtain ⟨s', hse, hsd, hs1, hsnd⟩ := ihs hs
    refine ⟨s'.negate, fun x => ?_, hsnd, fun h1 => ?_, ?_⟩
    · rw [Formula.negate_eval, hse]; rfl
    · obtain ⟨hs1d, hs1n⟩ := hs1 h1
      exact ⟨hs1n, Nat.le_trans (Formula.negate_negate_depth_le s') hs1d⟩
    · exact Nat.le_trans (Formula.negate_negate_depth_le s') hsd
  | and l r ihl ihr =>
    intro hs
    simp only [Formula.size] at hs
    have hlpos := l.size_pos
    have hrpos := r.size_pos
    have hl1 : l.size = 1 := by omega
    have hr1 : r.size = 1 := by omega
    obtain ⟨l', hle, _, hl1_spec, _⟩ := ihl (by omega)
    obtain ⟨r', hre, _, hr1_spec, _⟩ := ihr (by omega)
    obtain ⟨hld, hlnd⟩ := hl1_spec hl1
    obtain ⟨hrd, hrnd⟩ := hr1_spec hr1
    refine ⟨.and l' r', fun x => ?_, ?_, fun h1 => by simp only [Formula.size] at h1; omega, ?_⟩
    · simp [Formula.eval, hle, hre]
    · simp only [Formula.depth]; omega
    · simp only [Formula.negate, Formula.depth]; omega
  | or l r ihl ihr =>
    intro hs
    simp only [Formula.size] at hs
    have hlpos := l.size_pos
    have hrpos := r.size_pos
    have hl1 : l.size = 1 := by omega
    have hr1 : r.size = 1 := by omega
    obtain ⟨l', hle, _, hl1_spec, _⟩ := ihl (by omega)
    obtain ⟨r', hre, _, hr1_spec, _⟩ := ihr (by omega)
    obtain ⟨hld, hlnd⟩ := hl1_spec hl1
    obtain ⟨hrd, hrnd⟩ := hr1_spec hr1
    refine ⟨.or l' r', fun x => ?_, ?_, fun h1 => by simp only [Formula.size] at h1; omega, ?_⟩
    · simp [Formula.eval, hle, hre]
    · simp only [Formula.depth]; omega
    · simp only [Formula.negate, Formula.depth]; omega

/-- **Spira's Formula Depth Balancing Theorem (`spira_depth_balancing`)**:
    For every `k : Nat` and every De Morgan formula `F` with `F.size ≤ spiraCap k`,
    there exists an equivalent De Morgan formula `F'` (`∀ x, F'.eval x = F.eval x`)
    of depth at most `3 * k + 2`!
    Since `spiraCap k = Ω((3/2)^k)`, any formula of size `L` is balanced to depth
    `O(log L)`! -/
theorem spira_depth_balancing :
    ∀ (k : Nat) (F : Formula), F.size ≤ spiraCap k →
      ∃ F' : Formula, (∀ x, F'.eval x = F.eval x) ∧ F'.depth ≤ 3 * k + 2 := by
  intro k
  induction k with
  | zero =>
    intro F hsz
    obtain ⟨F', hev, hdp, _⟩ := base_size_le_two F hsz
    exact ⟨F', hev, hdp⟩
  | succ k ih =>
    intro F hsz
    by_cases hsmall : F.size ≤ spiraCap k
    · obtain ⟨F', hev, hdp⟩ := ih F hsmall
      exact ⟨F', hev, by omega⟩
    · -- `spiraCap k < F.size ≤ (3 * spiraCap k) / 2`
      let limit := spiraCap k
      have hcap : 2 ≤ spiraCap k := spiraCap_ge_two k
      have hlim : 1 ≤ limit := by dsimp [limit]; omega
      have hF : limit < F.size := by dsimp [limit]; omega
      obtain ⟨hG_le, hG_big⟩ := findSep_bounds limit F hF hlim
      let C := (findSep limit F).1
      let G := (findSep limit F).2
      have hfill : C.fill G = F := findSep_fill limit F
      have hC_le : (C.fill (.const true)).size ≤ spiraCap k := by
        rw [Ctx.fill_size]
        have hF_eq : F.size = C.size + G.size := by rw [← hfill, Ctx.fill_size]
        have hF_le : F.size ≤ (3 * spiraCap k) / 2 := hsz
        simp only [Formula.size]
        have hG_big' : spiraCap k + 1 ≤ 2 * G.size := hG_big
        omega
      have hCF_le : (C.fill (.const false)).size ≤ spiraCap k := by
        simpa [Ctx.fill_size, Formula.size] using hC_le
      obtain ⟨G', hG'ev, hG'dp⟩ := ih G hG_le
      obtain ⟨CT', hCT'ev, hCT'dp⟩ := ih (C.fill (.const true)) hC_le
      obtain ⟨CF', hCF'ev, hCF'dp⟩ := ih (C.fill (.const false)) hCF_le
      refine ⟨muxFormula G' CT' CF', ?_, ?_⟩
      · intro x
        have hm := muxFormula_eval C G x
        rw [hfill] at hm
        simp only [muxFormula, Formula.eval] at hm ⊢
        rw [hG'ev x, hCT'ev x, hCF'ev x]
        exact hm
      · have hdp := muxFormula_depth G' CT' CF'
        omega

end ComplexityTheory.SpiraBalancing

#print axioms ComplexityTheory.SpiraBalancing.ctx_eval_mux
#print axioms ComplexityTheory.SpiraBalancing.findSep_bounds
#print axioms ComplexityTheory.SpiraBalancing.spira_depth_balancing
