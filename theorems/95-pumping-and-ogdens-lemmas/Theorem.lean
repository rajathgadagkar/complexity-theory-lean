/-!
# The Pumping Lemma (Regular & Context-Free) and Ogden's Lemma

Authors of the original theorems:
  - Michael O. Rabin and Dana Scott (1959), "Finite automata and their decision problems",
    IBM Journal of Research and Development 3(2), 114–125 (Regular Pumping Lemma).
  - Yehoshua Bar-Hillel, Micha Perles, and Eli Shamir (1961), "On formal properties of
    simple phrase structure grammars", Zeitschrift für Phonetik, Sprachwissenschaft
    und Kommunikationsforschung 14, 143–172 (CFG Pumping Lemma).
  - William F. Ogden (1968), "A helpful result for proving inherent ambiguity",
    Mathematical Systems Theory 2(3), 191–194 (Ogden's Lemma).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the three foundational pumping theorems of formal language theory:

1. **Regular Pumping Lemma (`regular_pumping_lemma`)**:
   Every DFA with $n$ states accepting a word $w$ of length $|w| \ge n$ decomposes
   $w = x y z$ with $|y| \ge 1$, $|xy| \le n$, and $x y^k z \in L(M)$ for all $k \ge 0$.

2. **Ogden's Lemma (`cfg_ogden_lemma`)**:
   For any Chomsky Normal Form (CNF) grammar $G$ with $N$ nonterminals and any
   derivation tree $t$ with at least $2^{N+1}$ marked positions, $t$ decomposes into
   $w = u v w' x y$ such that:
   - $v$ or $x$ contains at least one marked position (so $|vx| \ge 1$),
   - $w'$ contains at least one marked position,
   - $v w' x$ contains at most $2^{N+2}$ marked positions,
   - $u v^k w' x^k y \in L(G)$ for all $k \ge 0$.

3. **CFG Pumping Lemma (`cfg_pumping_lemma`)**:
   Derived as an immediate corollary of `cfg_ogden_lemma` by marking every position
   of the string!
-/

namespace ComplexityTheory.PumpingAndOgdens

def repeatList {α : Type} (xs : List α) : Nat → List α
  | 0 => []
  | k + 1 => xs ++ repeatList xs k

/-! ## Section 1: Regular Pumping Lemma via DFA State Pigeonhole -/

structure DFA (Alpha : Type) (n : Nat) where
  step : Fin n → Alpha → Fin n
  start : Fin n
  accept : Fin n → Bool

def DFA.run {Alpha : Type} {n : Nat} (M : DFA Alpha n) (q : Fin n) : List Alpha → Fin n
  | [] => q
  | a :: xs => M.run (M.step q a) xs

def DFA.accepts {Alpha : Type} {n : Nat} (M : DFA Alpha n) (w : List Alpha) : Bool :=
  M.accept (M.run M.start w) = true

theorem dfa_run_append {Alpha : Type} {n : Nat} (M : DFA Alpha n) (q : Fin n) (u v : List Alpha) :
    M.run q (u ++ v) = M.run (M.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a xs ih => exact ih (M.step q a)

theorem dfa_run_repeatList {Alpha : Type} {n : Nat} (M : DFA Alpha n) (q : Fin n) (y : List Alpha)
    (hloop : M.run q y = q) (k : Nat) :
    M.run q (repeatList y k) = q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatList]
    rw [dfa_run_append, hloop, ih]

private theorem pigeonhole_fin {n m : Nat} (f : Fin m → Fin n) (hm : n < m) :
    ∃ i j : Fin m, i.val < j.val ∧ f i = f j := by
  induction n generalizing m with
  | zero =>
    have : Fin 0 := f ⟨0, by omega⟩
    exact Fin.elim0 this
  | succ n ih =>
    by_cases hlast : ∃ i j : Fin m, i.val < j.val ∧ f i = ⟨n, Nat.lt_succ_self n⟩ ∧ f j = ⟨n, Nat.lt_succ_self n⟩
    · obtain ⟨i, j, hij, hi, hj⟩ := hlast
      exact ⟨i, j, hij, hi.trans hj.symm⟩
    · by_cases hex : ∃ i₀ : Fin m, f i₀ = ⟨n, Nat.lt_succ_self n⟩
      · obtain ⟨i₀, hi₀⟩ := hex
        let g : Fin (m - 1) → Fin n := fun k =>
          let idx : Fin m := if k.val < i₀.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
          ⟨(f idx).val, by
            have hne : (f idx).val ≠ n := by
              intro hval
              have hfeq : f idx = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hval
              by_cases hlt : k.val < i₀.val
              · have hidx : idx = ⟨k.val, by omega⟩ := by simp [idx, hlt]
                rw [hidx] at hfeq
                exact hlast ⟨⟨k.val, by omega⟩, i₀, hlt, hfeq, hi₀⟩
              · have hidx : idx = ⟨k.val + 1, by omega⟩ := by simp [idx, hlt]
                rw [hidx] at hfeq
                exact hlast ⟨i₀, ⟨k.val + 1, by omega⟩, by simp; omega, hi₀, hfeq⟩
            have := (f idx).isLt
            omega⟩
        have hm1 : n < m - 1 := by omega
        obtain ⟨k₁, k₂, hk, hgk⟩ := ih g hm1
        let idx₁ : Fin m := if k₁.val < i₀.val then ⟨k₁.val, by omega⟩ else ⟨k₁.val + 1, by omega⟩
        let idx₂ : Fin m := if k₂.val < i₀.val then ⟨k₂.val, by omega⟩ else ⟨k₂.val + 1, by omega⟩
        refine ⟨idx₁, idx₂, ?_, ?_⟩
        · dsimp only [idx₁, idx₂]
          split <;> split <;> simp <;> omega
        · have hval : (f idx₁).val = (f idx₂).val := by
            simpa [g] using congrArg Fin.val hgk
          exact Fin.ext hval
      · let g : Fin m → Fin n := fun k =>
          ⟨(f k).val, by
            have hne : (f k).val ≠ n := fun h => hex ⟨k, Fin.ext h⟩
            have := (f k).isLt
            omega⟩
        obtain ⟨i, j, hij, hgk⟩ := ih g (by omega)
        exact ⟨i, j, hij, Fin.ext (by simpa [g] using congrArg Fin.val hgk)⟩

/-- **The Regular Pumping Lemma (`regular_pumping_lemma`)**:
    For any `n`-state DFA `M` and accepted word `w` with `n ≤ w.length`,
    there exist `x, y, z` such that `w = x ++ y ++ z`, `1 ≤ y.length`,
    `(x ++ y).length ≤ n`, and `M` accepts `x ++ repeatList y k ++ z` for all `k`. -/
theorem regular_pumping_lemma {Alpha : Type} {n : Nat} (M : DFA Alpha n) (w : List Alpha)
    (hw : n ≤ w.length) (hacc : M.accept (M.run M.start w) = true) :
    ∃ x y z : List Alpha,
      w = x ++ y ++ z ∧
      1 ≤ y.length ∧
      (x ++ y).length ≤ n ∧
      ∀ k : Nat, M.accept (M.run M.start (x ++ repeatList y k ++ z)) = true := by
  let f : Fin (n + 1) → Fin n := fun i => M.run M.start (w.take i.val)
  obtain ⟨i, j, hij, hfeq⟩ := pigeonhole_fin f (Nat.lt_succ_self n)
  let x := w.take i.val
  let y := (w.take j.val).drop i.val
  let z := w.drop j.val
  refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
  · have hi_le : i.val ≤ j.val := Nat.le_of_lt hij
    have hj_le : j.val ≤ w.length := by have := j.isLt; omega
    have h1 : x ++ y = w.take j.val := by
      dsimp only [x, y]
      have htake : w.take i.val = (w.take j.val).take i.val := by
        rw [List.take_take, Nat.min_eq_left hi_le]
      rw [htake, List.take_append_drop]
    rw [h1, List.take_append_drop]
  · dsimp only [y]
    rw [List.length_drop, List.length_take]
    have hj_le : j.val ≤ w.length := by have := j.isLt; omega
    rw [Nat.min_eq_left hj_le]
    omega
  · dsimp only [x, y]
    have hi_le : i.val ≤ j.val := Nat.le_of_lt hij
    have h1 : w.take i.val ++ (w.take j.val).drop i.val = w.take j.val := by
      have htake : w.take i.val = (w.take j.val).take i.val := by
        rw [List.take_take, Nat.min_eq_left hi_le]
      rw [htake, List.take_append_drop]
    rw [h1, List.length_take]
    have hj_le : j.val ≤ n := by have := j.isLt; omega
    exact Nat.le_trans (Nat.min_le_left _ _) hj_le
  · intro k
    have hi_le : i.val ≤ j.val := Nat.le_of_lt hij
    have hxy : x ++ y = w.take j.val := by
      dsimp only [x, y]
      have htake : w.take i.val = (w.take j.val).take i.val := by
        rw [List.take_take, Nat.min_eq_left hi_le]
      rw [htake, List.take_append_drop]
    have hloop : M.run (M.run M.start x) y = M.run M.start x := by
      rw [← dfa_run_append, hxy]
      exact hfeq.symm
    have hrun : M.run M.start (x ++ repeatList y k ++ z) = M.run M.start w := by
      rw [dfa_run_append, dfa_run_append, dfa_run_repeatList M (M.run M.start x) y hloop k]
      have hf' : M.run M.start x = M.run M.start (w.take j.val) := hfeq
      rw [hf', ← dfa_run_append, List.take_append_drop]
    rw [hrun]
    exact hacc

/-! ## Section 2: Chomsky Normal Form & Ogden's Lemma -/

/-- Context-free grammar in Chomsky Normal Form with `N` nonterminals (`Fin N`). -/
structure CNF (α : Type) (N : Nat) where
  start : Fin N
  termRule : Fin N → α → Prop
  binRule : Fin N → Fin N → Fin N → Prop

/-- Marked parse tree for a CNF grammar, where each leaf carries a terminal and a Boolean mark. -/
inductive ParseTree {α : Type} {N : Nat} (G : CNF α N) : Fin N → Type where
  | leaf (A : Fin N) (a : α) (marked : Bool) (h : G.termRule A a) : ParseTree G A
  | node (A B C : Fin N) (h : G.binRule A B C)
      (left : ParseTree G B) (right : ParseTree G C) : ParseTree G A

def ParseTree.yield {α : Type} {N : Nat} {G : CNF α N} :
    {A : Fin N} → ParseTree G A → List (α × Bool)
  | _, .leaf _ a m _ => [(a, m)]
  | _, .node _ _ _ _ l r => l.yield ++ r.yield

def ParseTree.markedCount {α : Type} {N : Nat} {G : CNF α N} {A : Fin N}
    (t : ParseTree G A) : Nat :=
  (t.yield.filter (·.2)).length

theorem ParseTree.markedCount_node {α : Type} {N : Nat} {G : CNF α N}
    {A B C : Fin N} (h : G.binRule A B C)
    (l : ParseTree G B) (r : ParseTree G C) :
    (ParseTree.node A B C h l r).markedCount = l.markedCount + r.markedCount := by
  simp [ParseTree.markedCount, ParseTree.yield, List.filter_append, List.length_append]

/-- Language of a CNF grammar (unmarked yields of valid parse trees from `G.start`). -/
def CNF.generates {α : Type} {N : Nat} (G : CNF α N) (w : List α) : Prop :=
  ∃ t : ParseTree G G.start, t.yield.map (·.1) = w

/-- A parse-tree context `TreeCtx G A B` is a `ParseTree G A` with a single hole of
    nonterminal `B`, producing `(u, x)` around the hole. -/
inductive TreeCtx {α : Type} {N : Nat} (G : CNF α N) (A : Fin N) : Fin N → Type where
  | hole : TreeCtx G A A
  | left (B C D : Fin N) (h : G.binRule B C D)
      (ctx : TreeCtx G A B) (right : ParseTree G D) : TreeCtx G A C
  | right (B C D : Fin N) (h : G.binRule B C D)
      (left : ParseTree G C) (ctx : TreeCtx G A B) : TreeCtx G A D

def TreeCtx.plug {α : Type} {N : Nat} {G : CNF α N} {A B : Fin N} :
    TreeCtx G A B → ParseTree G B → ParseTree G A
  | .hole, t => t
  | .left _ _ _ h ctx r, t => ctx.plug (.node _ _ _ h t r)
  | .right _ _ _ h l ctx, t => ctx.plug (.node _ _ _ h l t)

def TreeCtx.yieldCtx {α : Type} {N : Nat} {G : CNF α N} {A B : Fin N} :
    TreeCtx G A B → List (α × Bool) × List (α × Bool)
  | .hole => ([], [])
  | .left _ _ _ _ ctx r =>
    let (u, x) := ctx.yieldCtx
    (u, r.yield ++ x)
  | .right _ _ _ _ l ctx =>
    let (u, x) := ctx.yieldCtx
    (u ++ l.yield, x)

theorem TreeCtx.plug_yield {α : Type} {N : Nat} {G : CNF α N} {A B : Fin N}
    (ctx : TreeCtx G A B) (t : ParseTree G B) :
    (ctx.plug t).yield = (ctx.yieldCtx).1 ++ t.yield ++ (ctx.yieldCtx).2 := by
  induction ctx with
  | hole => simp [TreeCtx.plug, TreeCtx.yieldCtx]
  | left _ _ _ h ctx r ih =>
    simp only [TreeCtx.plug, TreeCtx.yieldCtx]
    rw [ih]
    simp [ParseTree.yield, List.append_assoc]
  | right _ _ _ h l ctx ih =>
    simp only [TreeCtx.plug, TreeCtx.yieldCtx]
    rw [ih]
    simp [ParseTree.yield, List.append_assoc]

def TreeCtx.comp {α : Type} {N : Nat} {G : CNF α N} {A B C : Fin N}
    (outer : TreeCtx G A B) : TreeCtx G B C → TreeCtx G A C
  | .hole => outer
  | .left B' C' D' h ctx r => .left B' C' D' h (outer.comp ctx) r
  | .right B' C' D' h l ctx => .right B' C' D' h l (outer.comp ctx)

theorem TreeCtx.comp_plug {α : Type} {N : Nat} {G : CNF α N} {A B C : Fin N}
    (outer : TreeCtx G A B) (inner : TreeCtx G B C) (t : ParseTree G C) :
    (outer.comp inner).plug t = outer.plug (inner.plug t) := by
  induction inner with
  | hole => rfl
  | left _ _ _ h ctx r ih => exact ih (.node _ _ _ h t r)
  | right _ _ _ h l ctx ih => exact ih (.node _ _ _ h l t)

def TreeCtx.iter {α : Type} {N : Nat} {G : CNF α N} {B : Fin N}
    (ctx : TreeCtx G B B) : Nat → TreeCtx G B B
  | 0 => .hole
  | k + 1 => ctx.comp (ctx.iter k)

theorem TreeCtx.iter_yield {α : Type} {N : Nat} {G : CNF α N} {B : Fin N}
    (ctx : TreeCtx G B B) (t : ParseTree G B) (k : Nat) :
    ((ctx.iter k).plug t).yield =
      repeatList (ctx.yieldCtx).1 k ++ t.yield ++ repeatList (ctx.yieldCtx).2 k := by
  induction k with
  | zero => simp [TreeCtx.iter, TreeCtx.plug, repeatList]
  | succ k ih =>
    simp only [TreeCtx.iter]
    rw [TreeCtx.comp_plug, TreeCtx.plug_yield, ih]
    simp only [repeatList, List.append_assoc]
    -- `v ++ (repeatList v k ++ t.yield ++ repeatList x k) ++ x`
    have happ : ∀ (a b c d : List (α × Bool)),
        a ++ (b ++ c ++ d) = (a ++ b) ++ c ++ d := fun a b c d => by simp [List.append_assoc]
    -- Also `(repeatList x k ++ x)` vs `x ++ repeatList x k`: need `repeatList` comm!
    have hrep : ∀ (xs : List (α × Bool)) (n : Nat),
        repeatList xs n ++ xs = xs ++ repeatList xs n := by
      intro xs n
      induction n with
      | zero => simp [repeatList]
      | succ n ihn => simp [repeatList, List.append_assoc, ihn]
    rw [hrep (ctx.yieldCtx).2 k]

/-- A decomposition of `t : ParseTree G A` at a branch-marked path of length `d`:
    returns a list of `d` intermediate `(B, ctx, subtree)` steps?
    Simpler: an inductive predicate or function returning a list of `(B : Fin N)`
    along with contexts! Actually, let's define `BranchPath G A` directly as a
    structure/inductive or prove `exists_branch_path` returning a list of
    `Σ B : Fin N, TreeCtx G A B × ParseTree G B`! -/
private def BranchStep {α : Type} {N : Nat} (G : CNF α N) (A : Fin N) :=
  Σ B : Fin N, TreeCtx G A B × ParseTree G B

private def markedSum {α : Type} (xs : List (α × Bool)) : Nat :=
  (xs.filter (·.2)).length

private theorem markedSum_append {α : Type} (xs ys : List (α × Bool)) :
    markedSum (xs ++ ys) = markedSum xs + markedSum ys := by
  simp [markedSum, List.filter_append, List.length_append]

private theorem find_minimal_heavy {α : Type} {N : Nat} {G : CNF α N} :
    ∀ {A : Fin N} (t : ParseTree G A) (M : Nat),
      1 ≤ M → M ≤ t.markedCount →
      ∃ (B : Fin N) (ctx : TreeCtx G A B) (t₀ : ParseTree G B),
        ctx.plug t₀ = t ∧ M ≤ t₀.markedCount ∧ t₀.markedCount < 2 * M := by
  intro A t M hM1 hMt
  induction t with
  | leaf A a m h =>
    refine ⟨A, .hole, .leaf A a m h, rfl, hMt, ?_⟩
    simp [ParseTree.markedCount, ParseTree.yield]
    cases m <;> simp <;> omega
  | node A B C h l r ihl ihr =>
    by_cases hsmall : (ParseTree.node A B C h l r).markedCount < 2 * M
    · exact ⟨A, .hole, .node A B C h l r, rfl, hMt, hsmall⟩
    · rw [ParseTree.markedCount_node] at hsmall
      have hge : 2 * M ≤ l.markedCount + r.markedCount := by omega
      by_cases hl : M ≤ l.markedCount
      · obtain ⟨D, ctx, t₀, hplug, h1, h2⟩ := ihl hl
        refine ⟨D, (TreeCtx.left A B C h .hole r).comp ctx, t₀, ?_, h1, h2⟩
        rw [TreeCtx.comp_plug, hplug]; rfl
      · have hr : M ≤ r.markedCount := by omega
        obtain ⟨D, ctx, t₀, hplug, h1, h2⟩ := ihr hr
        refine ⟨D, (TreeCtx.right A B C h l .hole).comp ctx, t₀, ?_, h1, h2⟩
        rw [TreeCtx.comp_plug, hplug]; rfl

private inductive BranchChain {α : Type} {N : Nat} (G : CNF α N) : Nat → Fin N → Type where
  | base (B : Fin N) (t : ParseTree G B) (hm : 1 ≤ t.markedCount) : BranchChain G 0 B
  | step {d : Nat} (A B : Fin N) (ctx : TreeCtx G A B)
      (hne : 1 ≤ markedSum (ctx.yieldCtx).1 + markedSum (ctx.yieldCtx).2)
      (rest : BranchChain G d B) : BranchChain G (d + 1) A

private def BranchChain.plug {α : Type} {N : Nat} {G : CNF α N} :
    {d : Nat} → {A : Fin N} → BranchChain G d A → ParseTree G A
  | _, _, .base _ t _ => t
  | _, _, .step _ _ ctx _ rest => ctx.plug rest.plug

private def BranchChain.prependCtx {α : Type} {N : Nat} {G : CNF α N}
    {A B : Fin N} (outer : TreeCtx G A B) :
    {d : Nat} → BranchChain G (d + 1) B → BranchChain G (d + 1) A
  | _, .step _ C ctx hne rest =>
    .step A C (outer.comp ctx) (by
      have hmark : ∀ {X Y : Fin N} (c₁ : TreeCtx G A X) (c₂ : TreeCtx G X Y),
          markedSum (c₂.yieldCtx).1 + markedSum (c₂.yieldCtx).2 ≤
          markedSum ((c₁.comp c₂).yieldCtx).1 + markedSum ((c₁.comp c₂).yieldCtx).2 := by
        intro X Y c₁ c₂
        induction c₂ with
        | hole => simp [TreeCtx.comp, TreeCtx.yieldCtx, markedSum]
        | left _ _ _ h c r ih =>
          simp only [TreeCtx.comp, TreeCtx.yieldCtx, markedSum_append] at ih ⊢
          omega
        | right _ _ _ h l c ih =>
          simp only [TreeCtx.comp, TreeCtx.yieldCtx, markedSum_append] at ih ⊢
          omega
      exact Nat.le_trans hne (hmark outer ctx)) rest

private theorem BranchChain.prependCtx_plug {α : Type} {N : Nat} {G : CNF α N}
    {A B : Fin N} (outer : TreeCtx G A B) {d : Nat} (c : BranchChain G (d + 1) B) :
    (BranchChain.prependCtx outer c).plug = outer.plug c.plug := by
  cases c with
  | step _ C ctx hne rest =>
    simp [BranchChain.prependCtx, BranchChain.plug, TreeCtx.comp_plug]

private theorem exists_branch_chain {α : Type} {N : Nat} {G : CNF α N} :
    ∀ {A : Fin N} (t : ParseTree G A) (d : Nat),
      2 ^ d ≤ t.markedCount →
      ∃ c : BranchChain G d A, c.plug = t := by
  intro A t
  induction t with
  | leaf A a m h =>
    intro d hd
    cases d with
    | zero => exact ⟨.base A (.leaf A a m h) hd, rfl⟩
    | succ d' =>
      have h1 : (ParseTree.leaf A a m h : ParseTree G A).markedCount ≤ 1 := by
        cases m <;> simp [ParseTree.markedCount, ParseTree.yield]
      have h2 : 2 ≤ 2 ^ (d' + 1) := by
        rw [Nat.pow_succ]; have : 1 ≤ 2 ^ d' := Nat.one_le_pow d' 2 (by omega); omega
      omega
  | node A B C h l r ihl ihr =>
    intro d hd
    cases d with
    | zero => exact ⟨.base A (.node A B C h l r) hd, rfl⟩
    | succ d' =>
      rw [ParseTree.markedCount_node] at hd
      by_cases hl0 : l.markedCount = 0
      · have hr : 2 ^ (d' + 1) ≤ r.markedCount := by omega
        obtain ⟨cr, hcr⟩ := ihr (d' + 1) hr
        refine ⟨BranchChain.prependCtx (.right A B C h l .hole) cr, ?_⟩
        rw [BranchChain.prependCtx_plug, hcr]; rfl
      · by_cases hr0 : r.markedCount = 0
        · have hl : 2 ^ (d' + 1) ≤ l.markedCount := by omega
          obtain ⟨cl, hcl⟩ := ihl (d' + 1) hl
          refine ⟨BranchChain.prependCtx (.left A B C h .hole r) cl, ?_⟩
          rw [BranchChain.prependCtx_plug, hcl]; rfl
        · have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by
            rw [Nat.pow_succ, Nat.mul_two]
          by_cases hl : 2 ^ d' ≤ l.markedCount
          · obtain ⟨cl, hcl⟩ := ihl d' hl
            have hne : 1 ≤ markedSum ((TreeCtx.left A B C h .hole r).yieldCtx).1 +
                markedSum ((TreeCtx.left A B C h .hole r).yieldCtx).2 := by
              simp only [TreeCtx.yieldCtx, markedSum, List.filter_nil, List.length_nil,
                List.append_nil, Nat.zero_add]
              change 1 ≤ r.markedCount
              omega
            exact ⟨.step A B (.left A B C h .hole r) hne cl, by simp [BranchChain.plug, TreeCtx.plug, hcl]⟩
          · have hr : 2 ^ d' ≤ r.markedCount := by omega
            obtain ⟨cr, hcr⟩ := ihr d' hr
            have hne : 1 ≤ markedSum ((TreeCtx.right A B C h l .hole).yieldCtx).1 +
                markedSum ((TreeCtx.right A B C h l .hole).yieldCtx).2 := by
              simp only [TreeCtx.yieldCtx, markedSum, List.filter_nil, List.length_nil,
                List.nil_append, Nat.add_zero]
              change 1 ≤ l.markedCount
              omega
            exact ⟨.step A C (.right A B C h l .hole) hne cr, by simp [BranchChain.plug, TreeCtx.plug, hcr]⟩

private def BranchChain.nodeAt {α : Type} {N : Nat} {G : CNF α N} :
    {d : Nat} → {A : Fin N} → BranchChain G d A → Fin (d + 1) → Fin N
  | _, A, _, ⟨0, _⟩ => A
  | _ + 1, _, .step _ _ _ _ rest, ⟨i + 1, hi⟩ => rest.nodeAt ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private def BranchChain.splitAt {α : Type} {N : Nat} {G : CNF α N} :
    {d : Nat} → {A : Fin N} → (c : BranchChain G d A) → (i : Fin (d + 1)) →
    TreeCtx G A (c.nodeAt i) × ParseTree G (c.nodeAt i)
  | _, _, .base _ t _, ⟨0, _⟩ => (.hole, t)
  | _ + 1, _, .step _ _ ctx _ rest, ⟨0, _⟩ => (.hole, ctx.plug rest.plug)
  | _ + 1, _, .step _ _ ctx _ rest, ⟨i + 1, hi⟩ =>
    let (outer, sub) := rest.splitAt ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    (ctx.comp outer, sub)

private theorem BranchChain.splitAt_plug {α : Type} {N : Nat} {G : CNF α N} :
    {d : Nat} → {A : Fin N} → (c : BranchChain G d A) → (i : Fin (d + 1)) →
    (c.splitAt i).1.plug (c.splitAt i).2 = c.plug := by
  intro d A c i
  induction c with
  | base B t hm =>
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi0; rfl
  | step A B ctx hne rest ih =>
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => rfl
    | succ iv' =>
      simp only [BranchChain.splitAt, BranchChain.plug]
      change (ctx.comp (rest.splitAt ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩).1).plug
        (rest.splitAt ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩).2 = ctx.plug rest.plug
      rw [TreeCtx.comp_plug, ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩]

private theorem BranchChain.split_between {α : Type} {N : Nat} {G : CNF α N} :
    {d : Nat} → {A : Fin N} → (c : BranchChain G d A) →
    (i j : Fin (d + 1)) → i.val < j.val →
    ∃ (mid : TreeCtx G (c.nodeAt i) (c.nodeAt j)) (sub : ParseTree G (c.nodeAt j)),
      1 ≤ markedSum (mid.yieldCtx).1 + markedSum (mid.yieldCtx).2 ∧
      1 ≤ sub.markedCount ∧
      mid.plug sub = (c.splitAt i).2 := by
  intro d A c
  induction c with
  | base B t hm =>
    intro i j hij
    have : i.val = 0 := by omega
    have : j.val = 0 := by omega
    omega
  | step A B ctx hne rest ih =>
    intro i j hij
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero => simp at hij
    | succ jv' =>
      cases iv with
      | zero =>
        let mid' := (rest.splitAt ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩).1
        let sub' := (rest.splitAt ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩).2
        change ∃ (mid : TreeCtx G A (rest.nodeAt ⟨jv', _⟩)) (sub : ParseTree G (rest.nodeAt ⟨jv', _⟩)),
          1 ≤ markedSum (mid.yieldCtx).1 + markedSum (mid.yieldCtx).2 ∧
          1 ≤ sub.markedCount ∧ mid.plug sub = ctx.plug rest.plug
        refine ⟨ctx.comp mid', sub', ?_, ?_, ?_⟩
        · have hmark : ∀ {X Y : Fin N} (c₁ : TreeCtx G A X) (c₂ : TreeCtx G X Y),
              markedSum (c₁.yieldCtx).1 + markedSum (c₁.yieldCtx).2 ≤
              markedSum ((c₁.comp c₂).yieldCtx).1 + markedSum ((c₁.comp c₂).yieldCtx).2 := by
            intro X Y c₁ c₂
            induction c₂ with
            | hole => simp [TreeCtx.comp]
            | left _ _ _ h c r ihc =>
              simp only [TreeCtx.comp, TreeCtx.yieldCtx, markedSum_append] at ihc ⊢
              omega
            | right _ _ _ h l c ihc =>
              simp only [TreeCtx.comp, TreeCtx.yieldCtx, markedSum_append] at ihc ⊢
              omega
          exact Nat.le_trans hne (hmark ctx mid')
        · clear ih
          have hsub_ge : ∀ {d' : Nat} {X : Fin N} (c' : BranchChain G d' X) (k : Fin (d' + 1)),
              1 ≤ (c'.splitAt k).2.markedCount := by
            intro d' X c' k
            induction c' with
            | base _ _ hm' =>
              have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
              subst hk; exact hm'
            | step _ _ ctx' _ rest' ih' =>
              rcases k with ⟨kv, hkv⟩
              cases kv with
              | zero =>
                simp only [BranchChain.splitAt]
                have h1 : 1 ≤ rest'.plug.markedCount := by
                  clear ih'
                  induction rest' with
                  | base _ _ hm'' => exact hm''
                  | step _ _ ctx'' _ rest'' ihr'' =>
                    simp only [BranchChain.plug, ParseTree.markedCount, TreeCtx.plug_yield] at ihr'' ⊢
                    change 1 ≤ markedSum ((ctx''.yieldCtx).1 ++ rest''.plug.yield ++ (ctx''.yieldCtx).2)
                    rw [markedSum_append, markedSum_append]
                    change 1 ≤ markedSum (ctx''.yieldCtx).1 + rest''.plug.markedCount +
                      markedSum (ctx''.yieldCtx).2
                    omega
                have hy := TreeCtx.plug_yield ctx' rest'.plug
                change 1 ≤ markedSum ((ctx'.plug rest'.plug).yield)
                rw [hy, markedSum_append, markedSum_append]
                change 1 ≤ markedSum (ctx'.yieldCtx).1 + rest'.plug.markedCount +
                  markedSum (ctx'.yieldCtx).2
                omega
              | succ kv' => exact ih' ⟨kv', Nat.lt_of_succ_lt_succ hkv⟩
          exact hsub_ge rest ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩
        · rw [TreeCtx.comp_plug, rest.splitAt_plug ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩]
      | succ iv' =>
        exact ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩ (by simp at hij; omega)

/-- **Ogden's Lemma (`cfg_ogden_lemma`)**:
    For any CNF grammar `G` with `N` nonterminals and any marked parse tree `t`
    with at least `2^(N + 1)` marked positions, `t.yield` decomposes into
    `u ++ v ++ w' ++ x ++ y` such that:
    1. `v` or `x` contains at least one marked position (hence `1 ≤ v.length + x.length`),
    2. `w'` contains at least one marked position,
    3. `v ++ w' ++ x` contains at most `2^(N + 2) - 1` marked positions,
    4. For every `k : Nat`, `G.generates (u ++ repeatList v k ++ w' ++ repeatList x k ++ y)`. -/
theorem cfg_ogden_lemma {α : Type} {N : Nat} (G : CNF α N) (t : ParseTree G G.start)
    (hm : 2 ^ (N + 1) ≤ t.markedCount) :
    ∃ u v w' x y : List (α × Bool),
      t.yield = u ++ v ++ w' ++ x ++ y ∧
      1 ≤ markedSum v + markedSum x ∧
      1 ≤ markedSum w' ∧
      markedSum (v ++ w' ++ x) < 2 ^ (N + 2) ∧
      ∀ k : Nat, G.generates ((u ++ repeatList v k ++ w' ++ repeatList x k ++ y).map (·.1)) := by
  have hM1 : 1 ≤ 2 ^ (N + 1) := Nat.one_le_pow (N + 1) 2 (by omega)
  obtain ⟨A₀, outer₀, t₀, hplug₀, ht₀_ge, ht₀_lt⟩ := find_minimal_heavy t (2 ^ (N + 1)) hM1 hm
  have hpowN : 2 ^ N ≤ t₀.markedCount := by
    have : 2 ^ N ≤ 2 ^ (N + 1) := by rw [Nat.pow_succ]; omega
    omega
  obtain ⟨chain, hchain⟩ := exists_branch_chain t₀ N hpowN
  obtain ⟨i, j, hij, hnode⟩ := pigeonhole_fin chain.nodeAt (Nat.lt_succ_self N)
  obtain ⟨mid, sub, hmid_ne, hsub_ne, hmid_plug⟩ := chain.split_between i j hij
  have hcast : ∀ {B₁ B₂ : Fin N} (heq : B₁ = B₂)
      (m : TreeCtx G B₁ B₂) (s : ParseTree G B₂),
      1 ≤ markedSum (m.yieldCtx).1 + markedSum (m.yieldCtx).2 →
      1 ≤ s.markedCount →
      ∃ (m' : TreeCtx G B₁ B₁) (s' : ParseTree G B₁),
        1 ≤ markedSum (m'.yieldCtx).1 + markedSum (m'.yieldCtx).2 ∧
        1 ≤ s'.markedCount ∧ m'.plug s' = m.plug s := by
    intro B₁ B₂ heq m s hm1 hs1
    subst heq
    exact ⟨m, s, hm1, hs1, rfl⟩
  obtain ⟨mid', sub', hmid'_ne, hsub'_ne, hmid'_plug_eq⟩ := hcast hnode mid sub hmid_ne hsub_ne
  have hmid'_plug : mid'.plug sub' = (chain.splitAt i).2 := hmid'_plug_eq.trans hmid_plug
  let B := chain.nodeAt i
  let outer : TreeCtx G G.start B := outer₀.comp (chain.splitAt i).1
  let u := (outer.yieldCtx).1
  let y := (outer.yieldCtx).2
  let v := (mid'.yieldCtx).1
  let x := (mid'.yieldCtx).2
  let w' := sub'.yield
  refine ⟨u, v, w', x, y, ?_, hmid'_ne, hsub'_ne, ?_, ?_⟩
  · have hty : (outer.plug (mid'.plug sub')).yield = t.yield := by
      dsimp only [outer]
      rw [TreeCtx.comp_plug, hmid'_plug, chain.splitAt_plug, hchain, hplug₀]
    rw [← hty, outer.plug_yield, mid'.plug_yield]
    simp [u, v, w', x, y, List.append_assoc]
  · have hle : (mid'.plug sub').markedCount ≤ t₀.markedCount := by
      rw [hmid'_plug, ← hchain, ← chain.splitAt_plug i]
      unfold ParseTree.markedCount
      rw [TreeCtx.plug_yield]
      change markedSum (chain.splitAt i).snd.yield ≤
        markedSum ((chain.splitAt i).fst.yieldCtx.1 ++ (chain.splitAt i).snd.yield ++ (chain.splitAt i).fst.yieldCtx.2)
      rw [markedSum_append, markedSum_append]
      omega
    have hlt2 : 2 * 2 ^ (N + 1) = 2 ^ (N + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
    have hsum : markedSum (v ++ w' ++ x) = (mid'.plug sub').markedCount := by
      unfold ParseTree.markedCount
      rw [TreeCtx.plug_yield]
      rfl
    omega
  · intro k
    refine ⟨outer.plug ((mid'.iter k).plug sub'), ?_⟩
    rw [outer.plug_yield, mid'.iter_yield]
    simp [u, v, w', x, y, List.append_assoc]

/-- **The Context-Free Pumping Lemma (`cfg_pumping_lemma`)**:
    Derived directly from Ogden's Lemma by marking every terminal leaf! -/
theorem cfg_pumping_lemma {α : Type} {N : Nat} (G : CNF α N) (t : ParseTree G G.start)
    (hmark : ∀ p ∈ t.yield, p.2 = true) (hlen : 2 ^ (N + 1) ≤ t.yield.length) :
    ∃ u v w' x y : List α,
      t.yield.map (·.1) = u ++ v ++ w' ++ x ++ y ∧
      1 ≤ v.length + x.length ∧
      (v ++ w' ++ x).length < 2 ^ (N + 2) ∧
      ∀ k : Nat, G.generates (u ++ repeatList v k ++ w' ++ repeatList x k ++ y) := by
  have hm : 2 ^ (N + 1) ≤ t.markedCount := by
    have hfilt : t.yield.filter (·.2) = t.yield := List.filter_eq_self.mpr hmark
    simpa [ParseTree.markedCount, hfilt] using hlen
  obtain ⟨u, v, w', x, y, hyield, hvx, _, hlt, hgen⟩ := cfg_ogden_lemma G t hm
  refine ⟨u.map (·.1), v.map (·.1), w'.map (·.1), x.map (·.1), y.map (·.1), ?_, ?_, ?_, ?_⟩
  · rw [hyield]
    simp [List.map_append]
  · have hv1 : markedSum v ≤ v.length := List.length_filter_le _ _
    have hx1 : markedSum x ≤ x.length := List.length_filter_le _ _
    simp only [List.length_map]
    omega
  · have hall : ∀ p ∈ v ++ w' ++ x, p.2 = true := by
      intro p hp
      apply hmark p
      rw [hyield]
      simp only [List.mem_append] at hp ⊢
      rcases hp with (hp | hp) | hp <;> simp [hp]
    have hfilt : (v ++ w' ++ x).filter (·.2) = v ++ w' ++ x := List.filter_eq_self.mpr hall
    have hlen_lt : (v ++ w' ++ x).length < 2 ^ (N + 2) := by
      rw [← hfilt]; exact hlt
    simpa [List.length_append, List.length_map] using hlen_lt
  · intro k
    have hk := hgen k
    simpa [List.map_append, repeatList_map] using hk
where
  repeatList_map {β γ : Type} (f : β → γ) (xs : List β) (k : Nat) :
      (repeatList xs k).map f = repeatList (xs.map f) k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [repeatList, List.map_append, ih]

end ComplexityTheory.PumpingAndOgdens

#print axioms ComplexityTheory.PumpingAndOgdens.regular_pumping_lemma
#print axioms ComplexityTheory.PumpingAndOgdens.cfg_ogden_lemma
#print axioms ComplexityTheory.PumpingAndOgdens.cfg_pumping_lemma
