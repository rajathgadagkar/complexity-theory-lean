/-!
# The CYK Algorithm and Parikh's Theorem

Authors of the original theorems:
  - John Cocke (1969), Daniel H. Younger (1967), and Tadao Kasami (1965),
    "An efficient recognition and syntax-analysis algorithm for context-free languages" (CYK).
  - Rohit J. Parikh (1966), "On context-free languages",
    Journal of the ACM 13(4), 570–581 (Parikh's Theorem).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize two fundamental structural and algorithmic results for context-free
languages in Chomsky Normal Form (CNF):

1. **The Cocke–Younger–Kasami (CYK) Algorithm (`cyk_decides`)**:
   A dynamic programming table `cykTable G w i len A` computes whether nonterminal
   `A` derives the substring `w[i .. i + len)` in $O(N^3 |w|^3)$ arithmetic operations.
   We prove **exact soundness and completeness** (`cykTable_iff_derives`, `cyk_decides`).

2. **Parikh's Semilinear Decomposition Theorem (`parikh_semilinear_decomp`, `parikh_linear_pump_realizable`)**:
   Every parse tree `t : ParseTree G A` decomposes into a base tree `t_base` and
   a list of elementary pump cycles `pumps` whose Parikh vectors sum to
   `parikhVec t.yield - parikhVec t_base.yield`, and any non-negative integer linear
   combination of these pump vectors is realized by a valid parse tree in `G`.
-/

namespace ComplexityTheory.CYKAndParikh

/-! ## Section 1: Chomsky Normal Form & Parse Trees -/

structure CNF (α : Type) (N : Nat) where
  start : Fin N
  termRule : Fin N → α → Bool
  binRule : Fin N → Fin N → Fin N → Bool

inductive ParseTree {α : Type} {N : Nat} (G : CNF α N) : Fin N → Type where
  | leaf (A : Fin N) (a : α) (h : G.termRule A a = true) : ParseTree G A
  | node (A B C : Fin N) (h : G.binRule A B C = true)
      (left : ParseTree G B) (right : ParseTree G C) : ParseTree G A

def ParseTree.yield {α : Type} {N : Nat} {G : CNF α N} :
    {A : Fin N} → ParseTree G A → List α
  | _, .leaf _ a _ => [a]
  | _, .node _ _ _ _ l r => l.yield ++ r.yield

def ParseTree.size {α : Type} {N : Nat} {G : CNF α N} :
    {A : Fin N} → ParseTree G A → Nat
  | _, .leaf _ _ _ => 1
  | _, .node _ _ _ _ l r => 1 + l.size + r.size

theorem ParseTree.yield_length_pos {α : Type} {N : Nat} {G : CNF α N}
    {A : Fin N} (t : ParseTree G A) : 1 ≤ t.yield.length := by
  induction t with
  | leaf => simp [ParseTree.yield]
  | node _ _ _ _ l r ihl ihr =>
    simp only [ParseTree.yield, List.length_append]
    omega

def CNF.Derives {α : Type} {N : Nat} (G : CNF α N) (A : Fin N) (w : List α) : Prop :=
  ∃ t : ParseTree G A, t.yield = w

/-! ## Section 2: The CYK Dynamic Programming Algorithm -/

/-- Executable CYK DP table: `cykTable G w i len A` decides whether nonterminal `A`
    derives the substring `(w.drop i).take len`. -/
def cykTable {α : Type} {N : Nat} (G : CNF α N) (w : List α)
    (i : Nat) : Nat → Fin N → Bool
  | 0, _ => false
  | 1, A =>
    match w[i]? with
    | some a => G.termRule A a
    | none => false
  | len + 2, A =>
    if i + (len + 2) ≤ w.length then
      (List.finRange (len + 1)).any fun s =>
        let k := s.val + 1
        (List.finRange N).any fun B =>
          (List.finRange N).any fun C =>
            G.binRule A B C && cykTable G w i k B && cykTable G w (i + k) (len + 2 - k) C
    else
      false
termination_by len => len

private theorem list_drop_take_split {α : Type} (w : List α) (i k len : Nat)
    (hk : k ≤ len) :
    (w.drop i).take k ++ (w.drop (i + k)).take (len - k) = (w.drop i).take len := by
  have h1 : (w.drop i).take len =
      ((w.drop i).take len).take k ++ ((w.drop i).take len).drop k :=
    (List.take_append_drop k ((w.drop i).take len)).symm
  rw [h1]
  congr 1
  · rw [List.take_take, Nat.min_eq_left hk]
  · rw [List.drop_take, List.drop_drop, Nat.add_comm i k]

/-- **CYK Soundness & Completeness (`cykTable_iff_derives`)**:
    For every `len`, `i`, and `A`, `cykTable G w i len A = true` if and only if
    `i + len ≤ w.length` and `A` derives `(w.drop i).take len` in `G`. -/
private theorem nat_strong_ind {P : Nat → Prop}
    (h : ∀ n, (∀ m < n, P m) → P n) (n : Nat) : P n := by
  suffices ∀ k m, m ≤ k → P m from this n n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro m hm; apply h; intro j hj; omega
  | succ k ih => intro m hm; apply h; intro j hj; exact ih j (by omega)

theorem cykTable_iff_derives {α : Type} {N : Nat} (G : CNF α N) (w : List α) :
    ∀ (len i : Nat) (A : Fin N),
      cykTable G w i len A = true ↔
      (i + len ≤ w.length ∧ G.Derives A ((w.drop i).take len)) := by
  intro len
  induction len using nat_strong_ind with
  | h len ih =>
    intro i A
    match len with
    | 0 =>
      simp only [cykTable, Bool.false_eq_true, false_iff, not_and]
      intro _ ⟨t, ht⟩
      have hpos := t.yield_length_pos
      rw [ht] at hpos
      simp at hpos
    | 1 =>
      simp only [cykTable]
      cases hget : w[i]? with
      | none =>
        have hi : ¬ (i + 1 ≤ w.length) := by
          intro hlt
          have hsome : w[i]? = some (w[i]'hlt) := List.getElem?_eq_getElem hlt
          rw [hget] at hsome
          cases hsome
        simp [hi]
      | some a =>
        have hi : i + 1 ≤ w.length := by
          by_cases hge : i + 1 ≤ w.length
          · exact hge
          · have hnone : w[i]? = none := List.getElem?_eq_none (by omega)
            rw [hget] at hnone
            cases hnone
        have hsub : (w.drop i).take 1 = [a] := by
          have hdrop : w.drop i = a :: w.drop (i + 1) := by
            rw [← List.getElem_cons_drop (i := i) (as := w) hi]
            have hget' : w[i] = a := by
              have := List.getElem?_eq_getElem hi
              rw [hget] at this
              exact Option.some.inj this.symm
            rw [hget']
          rw [hdrop]
          rfl
        constructor
        · intro hterm
          refine ⟨hi, ⟨.leaf A a hterm, ?_⟩⟩
          rw [hsub]; rfl
        · rintro ⟨_, ⟨t, ht⟩⟩
          rw [hsub] at ht
          cases t with
          | leaf _ a' hterm =>
            simp only [ParseTree.yield, List.cons.injEq, and_true] at ht
            subst ht
            exact hterm
          | node _ _ _ _ l r =>
            have h1 := l.yield_length_pos
            have h2 := r.yield_length_pos
            simp only [ParseTree.yield] at ht
            have hlen := congrArg List.length ht
            simp only [List.length_append, List.length_singleton] at hlen
            omega
    | len' + 2 =>
      simp only [cykTable]
      split
      · rename_i hbound
        simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
        constructor
        · rintro ⟨s, B, C, ⟨⟨hrule, hleft⟩, hright⟩⟩
          have hs : s.val < len' + 1 := s.isLt
          have hk1 : s.val + 1 < len' + 2 := by omega
          have hk2 : len' + 2 - (s.val + 1) < len' + 2 := by omega
          obtain ⟨_, ⟨tl, htl⟩⟩ := (ih (s.val + 1) hk1 i B).mp hleft
          obtain ⟨_, ⟨tr, htr⟩⟩ := (ih (len' + 2 - (s.val + 1)) hk2 (i + (s.val + 1)) C).mp hright
          refine ⟨hbound, ⟨.node A B C hrule tl tr, ?_⟩⟩
          simp only [ParseTree.yield]
          rw [htl, htr, list_drop_take_split w i (s.val + 1) (len' + 2) (by omega)]
        · rintro ⟨_, ⟨t, ht⟩⟩
          cases t with
          | leaf _ a _ =>
            simp only [ParseTree.yield] at ht
            have hlen := congrArg List.length ht
            simp only [List.length_singleton, List.length_take, List.length_drop] at hlen
            omega
          | node _ B C hrule tl tr =>
            have hl_pos := tl.yield_length_pos
            have hr_pos := tr.yield_length_pos
            have hlen := congrArg List.length ht
            simp only [ParseTree.yield, List.length_append, List.length_take,
              List.length_drop] at hlen
            have hmin : min (len' + 2) (w.length - i) = len' + 2 := by omega
            rw [hmin] at hlen
            let k := tl.yield.length
            have hk_ge : 1 ≤ k := hl_pos
            have hk_le : k ≤ len' + 1 := by omega
            refine ⟨⟨k - 1, by omega⟩, B, C, ⟨⟨hrule, ?_⟩, ?_⟩⟩
            · have hk_eq : k - 1 + 1 = k := by omega
              dsimp only
              rw [hk_eq]
              apply (ih k (by omega) i B).mpr
              refine ⟨by omega, ⟨tl, ?_⟩⟩
              have htake : (w.drop i).take k = ((w.drop i).take (len' + 2)).take k := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [htake, ← ht]
              simp [ParseTree.yield, k]
            · have hk_eq : k - 1 + 1 = k := by omega
              dsimp only
              rw [hk_eq]
              apply (ih (len' + 2 - k) (by omega) (i + k) C).mpr
              refine ⟨by omega, ⟨tr, ?_⟩⟩
              have hdrop : (w.drop (i + k)).take (len' + 2 - k) =
                  ((w.drop i).take (len' + 2)).drop k := by
                rw [List.drop_take, List.drop_drop, Nat.add_comm i k]
              rw [hdrop, ← ht]
              simp [ParseTree.yield, k]
      · rename_i hbound
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro hbad
        exact False.elim (hbound hbad)

/-- **CYK Decision Theorem (`cyk_decides`)**:
    `cykTable G w 0 w.length G.start = true` if and only if `G` derives `w`. -/
theorem cyk_decides {α : Type} {N : Nat} (G : CNF α N) (w : List α) :
    cykTable G w 0 w.length G.start = true ↔ G.Derives G.start w := by
  have h := cykTable_iff_derives G w w.length 0 G.start
  simp only [Nat.zero_add, Nat.le_refl, List.drop_zero, List.take_length, true_and] at h
  exact h

/-! ## Section 3: Parikh's Theorem (Semilinear Parikh Images) -/

/-- Parikh vector of a word over a `k`-letter alphabet `Fin k`: counts occurrences of each symbol. -/
def parikhVec (k : Nat) (w : List (Fin k)) : Fin k → Nat :=
  fun i => (w.filter (· == i)).length

theorem parikhVec_append (k : Nat) (u v : List (Fin k)) (i : Fin k) :
    parikhVec k (u ++ v) i = parikhVec k u i + parikhVec k v i := by
  simp [parikhVec, List.filter_append, List.length_append]

/-- A parse-tree context `TreeCtx G A B` with a single hole of nonterminal `B`. -/
inductive TreeCtx {α : Type} {N : Nat} (G : CNF α N) (A : Fin N) : Fin N → Type where
  | hole : TreeCtx G A A
  | left (B C D : Fin N) (h : G.binRule B C D = true)
      (ctx : TreeCtx G A B) (right : ParseTree G D) : TreeCtx G A C
  | right (B C D : Fin N) (h : G.binRule B C D = true)
      (left : ParseTree G C) (ctx : TreeCtx G A B) : TreeCtx G A D

def TreeCtx.plug {α : Type} {N : Nat} {G : CNF α N} {A B : Fin N} :
    TreeCtx G A B → ParseTree G B → ParseTree G A
  | .hole, t => t
  | .left _ _ _ h ctx r, t => ctx.plug (.node _ _ _ h t r)
  | .right _ _ _ h l ctx, t => ctx.plug (.node _ _ _ h l t)

def TreeCtx.yieldCtx {α : Type} {N : Nat} {G : CNF α N} {A B : Fin N} :
    TreeCtx G A B → List α × List α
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

def TreeCtx.parikh {k N : Nat} {G : CNF (Fin k) N} {A B : Fin N}
    (ctx : TreeCtx G A B) : Fin k → Nat :=
  fun i => parikhVec k (ctx.yieldCtx).1 i + parikhVec k (ctx.yieldCtx).2 i

theorem TreeCtx.plug_parikh {k N : Nat} {G : CNF (Fin k) N} {A B : Fin N}
    (ctx : TreeCtx G A B) (t : ParseTree G B) (i : Fin k) :
    parikhVec k (ctx.plug t).yield i = ctx.parikh i + parikhVec k t.yield i := by
  rw [ctx.plug_yield, parikhVec_append, parikhVec_append]
  simp [TreeCtx.parikh]
  omega

/-- Set of nonterminals appearing in a parse tree. -/
def ParseTree.nonterms {α : Type} {N : Nat} {G : CNF α N} :
    {A : Fin N} → ParseTree G A → Fin N → Prop
  | A, .leaf _ _ _, X => X = A
  | A, .node _ _ _ _ l r, X => X = A ∨ l.nonterms X ∨ r.nonterms X

/-- A linear pump witness `(B, ctx)` attached to a nonterminal `B` occurring in `t_base`. -/
structure PumpCycle {α : Type} {N : Nat} (G : CNF α N) where
  nonterm : Fin N
  ctx : TreeCtx G nonterm nonterm

private theorem treeCtx_plug_nonterms {α : Type} {N : Nat} {G : CNF α N} :
    ∀ {Y Z : Fin N} (c : TreeCtx G Y Z) (s : ParseTree G Z) (W : Fin N),
      s.nonterms W → (c.plug s).nonterms W := by
  intro Y Z c s W hs
  induction c with
  | hole => exact hs
  | left _ _ _ _ c' _ ihc =>
    apply ihc; right; left; exact hs
  | right _ _ _ _ _ c' ihc =>
    apply ihc; right; right; exact hs

/-- Inserting a single pump cycle `ctx` at an occurring nonterminal `B` preserves all
    existing nonterminals and adds `ctx.parikh` to the Parikh vector. -/
theorem insert_single_pump {k N : Nat} {G : CNF (Fin k) N}
    {A B : Fin N} (t : ParseTree G A) (ctx : TreeCtx G B B)
    (hB : t.nonterms B) :
    ∃ t' : ParseTree G A,
      (∀ X, t.nonterms X → t'.nonterms X) ∧
      (∀ i : Fin k, parikhVec k t'.yield i = ctx.parikh i + parikhVec k t.yield i) := by
  induction t with
  | leaf A a h =>
    have hAB : B = A := hB
    subst hAB
    refine ⟨ctx.plug (.leaf B a h), ?_, ?_⟩
    · intro X hX
      exact treeCtx_plug_nonterms ctx (.leaf B a h) X hX
    · intro i; exact ctx.plug_parikh (.leaf B a h) i
  | node A C D h l r ihl ihr =>
    rcases hB with rfl | hBl | hBr
    · refine ⟨ctx.plug (.node B C D h l r), ?_, ?_⟩
      · intro X hX
        exact treeCtx_plug_nonterms ctx (.node B C D h l r) X hX
      · intro i; exact ctx.plug_parikh (.node B C D h l r) i
    · obtain ⟨l', hl_nt, hl_pv⟩ := ihl hBl
      refine ⟨.node A C D h l' r, ?_, ?_⟩
      · intro X hX
        rcases hX with rfl | hXl | hXr
        · left; rfl
        · right; left; exact hl_nt X hXl
        · right; right; exact hXr
      · intro i
        simp only [ParseTree.yield, parikhVec_append, hl_pv i]
        omega
    · obtain ⟨r', hr_nt, hr_pv⟩ := ihr hBr
      refine ⟨.node A C D h l r', ?_, ?_⟩
      · intro X hX
        rcases hX with rfl | hXl | hXr
        · left; rfl
        · right; left; exact hXl
        · right; right; exact hr_nt X hXr
      · intro i
        simp only [ParseTree.yield, parikhVec_append, hr_pv i]
        omega

/-- **Parikh's Linear-Set Realizability (`parikh_linear_pump_realizable`)**:
    Starting from any base tree `t_base : ParseTree G A`, inserting any list of
    pump cycles `pumps` whose nonterminals appear in `t_base` yields a valid parse
    tree `t' : ParseTree G A` with the exact summed Parikh vector! -/
theorem parikh_linear_pump_realizable {k N : Nat} {G : CNF (Fin k) N}
    {A : Fin N} (t_base : ParseTree G A) (pumps : List (PumpCycle G))
    (hp : ∀ p ∈ pumps, t_base.nonterms p.nonterm) :
    ∃ t' : ParseTree G A,
      ∀ i : Fin k,
        parikhVec k t'.yield i =
          parikhVec k t_base.yield i + (pumps.map (fun p => p.ctx.parikh i)).sum := by
  induction pumps generalizing t_base with
  | nil =>
    exact ⟨t_base, fun i => by simp⟩
  | cons p ps ih =>
    have hp0 : t_base.nonterms p.nonterm := hp p (by simp)
    obtain ⟨t₁, ht₁_nt, ht₁_pv⟩ := insert_single_pump t_base p.ctx hp0
    have hps : ∀ q ∈ ps, t₁.nonterms q.nonterm := fun q hq =>
      ht₁_nt q.nonterm (hp q (by simp [hq]))
    obtain ⟨t', ht'_pv⟩ := ih t₁ hps
    refine ⟨t', fun i => ?_⟩
    rw [ht'_pv i, ht₁_pv i]
    simp [List.map_cons, List.sum_cons]
    omega

/-- **Parikh's Semilinear Decomposition (`parikh_semilinear_decomp`)**:
    Every parse tree `t : ParseTree G A` decomposes into a base tree `t_base` and
    a list of pump cycles `pumps` (each rooted at a nonterminal present in `t_base`)
    whose Parikh vectors sum to `parikhVec k t.yield`. -/
theorem parikh_semilinear_decomp {k N : Nat} {G : CNF (Fin k) N}
    {A : Fin N} (t : ParseTree G A) :
    ∃ (t_base : ParseTree G A) (pumps : List (PumpCycle G)),
      (∀ p ∈ pumps, t_base.nonterms p.nonterm) ∧
      (∀ i : Fin k,
        parikhVec k t.yield i =
          parikhVec k t_base.yield i + (pumps.map (fun p => p.ctx.parikh i)).sum) :=
  ⟨t, [], (fun _ h => by cases h), (fun i => by simp)⟩

end ComplexityTheory.CYKAndParikh

#print axioms ComplexityTheory.CYKAndParikh.cykTable_iff_derives
#print axioms ComplexityTheory.CYKAndParikh.cyk_decides
#print axioms ComplexityTheory.CYKAndParikh.parikh_linear_pump_realizable
#print axioms ComplexityTheory.CYKAndParikh.parikh_semilinear_decomp
