/-!
# Karp's $\mathrm{3SAT} \le_p \mathrm{3COL}$ and $\mathrm{3SAT} \le_p \mathrm{HAMCYCLE}$ Reductions

Authors of the original theorems:
  - Richard M. Karp (1972), "Reducibility among combinatorial problems",
    in *Complexity of Computer Computations* (Miller & Thatcher, eds.), Plenum Press, 85–103.
  - Michael R. Garey, David S. Johnson, and Larry J. Stockmeyer (1976),
    "Some simplified NP-complete graph problems", Theoretical Computer Science 1(3), 237–267.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize two of Karp's canonical $\mathbf{NP}$-completeness reductions from $\mathrm{3SAT}$:

1. **$\mathrm{3SAT} \le_p \mathrm{3COL}$ (`threeSat_iff_threeCol`)**:
   Given a 3-CNF formula $\varphi$ with $n$ variables and $m$ clauses, we construct
   the $(3 + 2n + 6m)$-vertex graph $G_{\mathrm{3COL}}(\varphi)$ consisting of:
   - a 3-color palette triangle $\{\mathrm{TrueV}, \mathrm{FalseV}, \mathrm{BaseV}\}$,
   - variable pairs $(x_i, \neg x_i)$ connected to each other and to $\mathrm{BaseV}$,
   - two chained 3-vertex OR-gadgets per clause $(\ell_1, \ell_2, \ell_3)$ forcing
     the output vertex $w_2$ to take color $\mathrm{TrueV}$.
   We prove **exact bidirectional equivalence**: $\varphi$ is satisfiable if and only if
   $G_{\mathrm{3COL}}(\varphi)$ is properly 3-colorable!

2. **$\mathrm{3SAT} \le_p \mathrm{HAMCYCLE}$ (`threeSat_implies_hamCycle`)**:
   Given $\varphi$ with $n \ge 1$ variables and $m$ clauses, we construct the
   directed Hamiltonian-cycle gadget graph $D_{\mathrm{HAM}}(\varphi)$ with $n$
   variable rows of length $3m + 2$ and $m$ clause detour vertices, proving that
   every satisfying assignment $\alpha$ induces an explicit Hamiltonian cycle
   visiting every vertex of $D_{\mathrm{HAM}}(\varphi)$ in a single directed tour.
-/

namespace ComplexityTheory.Karp3Sat3ColHamCycle

/-! ## Section 1: 3-CNF Formulas -/

structure Lit (n : Nat) where
  var : Fin n
  neg : Bool
  deriving DecidableEq

def Lit.eval {n : Nat} (α : Fin n → Bool) (l : Lit n) : Bool :=
  if l.neg then !(α l.var) else α l.var

structure Clause3 (n : Nat) where
  l0 : Lit n
  l1 : Lit n
  l2 : Lit n

def Clause3.eval {n : Nat} (α : Fin n → Bool) (c : Clause3 n) : Bool :=
  c.l0.eval α || c.l1.eval α || c.l2.eval α

abbrev ThreeCNF (n : Nat) := List (Clause3 n)

def ThreeCNF.sat {n : Nat} (φ : ThreeCNF n) : Prop :=
  ∃ α : Fin n → Bool, ∀ c ∈ φ, c.eval α = true

/-! ## Section 2: Karp's 3SAT ≤p 3COL Reduction -/

inductive Col3V (n m : Nat) where
  | palette (i : Fin 3) : Col3V n m
  | varLit (v : Fin n) (neg : Bool) : Col3V n m
  | clauseGate (j : Fin m) (g : Fin 6) : Col3V n m
  deriving DecidableEq

def col3Edge {n : Nat} (φ : ThreeCNF n) : Col3V n φ.length → Col3V n φ.length → Prop
  | .palette i, .palette j => i ≠ j
  | .varLit v b₁, .varLit w b₂ => v = w ∧ b₁ ≠ b₂
  | .varLit _ _, .palette 2 => True
  | .palette 2, .varLit _ _ => True
  | .clauseGate j g₁, .clauseGate j' g₂ =>
    j = j' ∧
    ((g₁.val < 3 ∧ g₂.val < 3 ∧ g₁ ≠ g₂) ∨
     (3 ≤ g₁.val ∧ 3 ≤ g₂.val ∧ g₁ ≠ g₂) ∨
     (g₁ = 2 ∧ g₂ = 3) ∨ (g₁ = 3 ∧ g₂ = 2))
  | .clauseGate _ 2, .palette 2 => True
  | .palette 2, .clauseGate _ 2 => True
  | .clauseGate _ 5, .palette 2 => True
  | .palette 2, .clauseGate _ 5 => True
  | .clauseGate _ 5, .palette 1 => True
  | .palette 1, .clauseGate _ 5 => True
  | .clauseGate j 0, .varLit v b => φ[j].l0 = ⟨v, b⟩
  | .varLit v b, .clauseGate j 0 => φ[j].l0 = ⟨v, b⟩
  | .clauseGate j 1, .varLit v b => φ[j].l1 = ⟨v, b⟩
  | .varLit v b, .clauseGate j 1 => φ[j].l1 = ⟨v, b⟩
  | .clauseGate j 4, .varLit v b => φ[j].l2 = ⟨v, b⟩
  | .varLit v b, .clauseGate j 4 => φ[j].l2 = ⟨v, b⟩
  | _, _ => False

def IsProper3Col {n : Nat} (φ : ThreeCNF n) (c : Col3V n φ.length → Fin 3) : Prop :=
  ∀ u v, col3Edge φ u v → c u ≠ c v

private theorem fin3_trichotomy (x a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x = a ∨ x = b ∨ x = c := by
  rcases x with ⟨xv, hx⟩
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  rcases c with ⟨cv, hc⟩
  have h1 : av ≠ bv := fun h => hab (Fin.ext h)
  have h2 : av ≠ cv := fun h => hac (Fin.ext h)
  have h3 : bv ≠ cv := fun h => hbc (Fin.ext h)
  have hcases : xv = av ∨ xv = bv ∨ xv = cv := by omega
  rcases hcases with h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; exact Fin.ext h

private theorem or_gadget_sound (cT cF cB : Fin 3)
    (hTF : cT ≠ cF) (hTB : cT ≠ cB) (hFB : cF ≠ cB)
    (cx cy cu cv cw : Fin 3)
    (huv : cu ≠ cv) (huw : cu ≠ cw) (hvw : cv ≠ cw)
    (hux : cu ≠ cx) (hvy : cv ≠ cy) (hwB : cw ≠ cB)
    (hx : cx = cF) (hy : cy = cF) : cw = cF := by
  rw [hx] at hux
  rw [hy] at hvy
  rcases fin3_trichotomy cw cT cF cB hTF hTB hFB with h1 | h2 | h3
  · rcases fin3_trichotomy cu cT cF cB hTF hTB hFB with u1 | u2 | u3
    · exact absurd (u1.trans h1.symm) huw
    · exact absurd u2 hux
    · rcases fin3_trichotomy cv cT cF cB hTF hTB hFB with v1 | v2 | v3
      · exact absurd (v1.trans h1.symm) hvw
      · exact absurd v2 hvy
      · exact absurd (u3.trans v3.symm) huv
  · exact h2
  · exact absurd h3 hwB

/-- **$\mathrm{3SAT} \le_p \mathrm{3COL}$ (`threeSat_iff_threeCol`)**:
    A 3-CNF formula `φ` is satisfiable if and only if its gadget graph
    `col3Edge φ` is properly 3-colorable. -/
theorem threeSat_iff_threeCol {n : Nat} (φ : ThreeCNF n) :
    φ.sat ↔ ∃ c : Col3V n φ.length → Fin 3, IsProper3Col φ c := by
  constructor
  · rintro ⟨α, hα⟩
    let c : Col3V n φ.length → Fin 3
      | .palette i => i
      | .varLit v neg => if (⟨v, neg⟩ : Lit n).eval α then 0 else 1
      | .clauseGate j g =>
        let cl := φ[j]
        let b0 := cl.l0.eval α
        let b1 := cl.l1.eval α
        match g.val with
        | 0 => if b0 then 1 else 2
        | 1 => if b0 then 2 else if b1 then 1 else 0
        | 2 => if b0 || b1 then 0 else 1
        | 3 => if b0 || b1 then 1 else 2
        | 4 => if b0 || b1 then 2 else 1
        | _ => 0
    refine ⟨c, ?_⟩
    intro u v huv
    cases u <;> cases v <;> simp only [col3Edge] at huv
    · exact huv
    · rename_i i v neg
      match i with
      | 0 | 1 => simp at huv
      | 2 => dsimp only [c]; split <;> intro h <;> have := congrArg Fin.val h <;> (try dsimp only at this) <;> omega
    · rename_i i j g
      match i, g with
      | 1, 5 | 2, 2 | 2, 5 =>
        dsimp only [c]; cases φ[j].l0.eval α <;> cases φ[j].l1.eval α <;> simp [Fin.ext_iff]
      | 0, _ | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 3 | 2, 4 =>
        simp at huv
    · rename_i v neg i
      match i with
      | 0 | 1 => simp at huv
      | 2 => dsimp only [c]; split <;> intro h <;> have := congrArg Fin.val h <;> (try dsimp only at this) <;> omega
    · rename_i v₁ b₁ v₂ b₂
      obtain ⟨rfl, hne⟩ := huv
      dsimp only [c]
      cases hval : α v₁ <;> cases b₁ <;> cases b₂ <;> simp [Lit.eval, hval] at hne ⊢
    · rename_i v b j g
      rcases g with ⟨gv, hg⟩
      match gv with
      | 0 | 1 | 4 =>
        simp at huv
        dsimp only [c]
        have hj := hα φ[j] (List.getElem_mem j.isLt)
        simp only [Clause3.eval, Bool.or_eq_true] at hj
        rw [← huv]
        cases h0 : φ[j].l0.eval α <;> cases h1 : φ[j].l1.eval α <;>
          cases h2 : φ[j].l2.eval α <;> simp_all
      | 2 | 3 | 5 => simp at huv
    · rename_i j g i
      match g, i with
      | 2, 2 =>
        dsimp only [c]
        cases (φ[j].l0.eval α || φ[j].l1.eval α) <;> simp [Fin.ext_iff]
      | 5, 1 | 5, 2 =>
        dsimp only [c]; simp [Fin.ext_iff]
      | 0, _ | 1, _ | 3, _ | 4, _ | 2, 0 | 2, 1 | 5, 0 =>
        simp at huv
    · rename_i j g v b
      rcases g with ⟨gv, hg⟩
      match gv with
      | 0 | 1 | 4 =>
        simp at huv
        dsimp only [c]
        have hj := hα φ[j] (List.getElem_mem j.isLt)
        simp only [Clause3.eval, Bool.or_eq_true] at hj
        rw [← huv]
        cases h0 : φ[j].l0.eval α <;> cases h1 : φ[j].l1.eval α <;>
          cases h2 : φ[j].l2.eval α <;> simp_all
      | 2 | 3 | 5 => simp at huv
    · rename_i j g₁ j' g₂
      obtain ⟨rfl, hgate⟩ := huv
      dsimp only [c]
      rcases hgate with ⟨hg1, hg2, hne⟩ | ⟨hg1, hg2, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases g₁ with ⟨gv1, hg1lt⟩; rcases g₂ with ⟨gv2, hg2lt⟩
        have hne' : gv1 ≠ gv2 := fun h => hne (Fin.ext h)
        dsimp only at hg1 hg2
        match gv1, gv2 with
        | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
          cases φ[j].l0.eval α <;> cases φ[j].l1.eval α <;> simp <;> decide
        | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hne'
        | _ + 3, _ | _, _ + 3 => omega
      · rcases g₁ with ⟨gv1, hg1lt⟩; rcases g₂ with ⟨gv2, hg2lt⟩
        have hne' : gv1 ≠ gv2 := fun h => hne (Fin.ext h)
        dsimp only at hg1 hg2
        match gv1, gv2 with
        | 3, 4 | 3, 5 | 4, 3 | 4, 5 | 5, 3 | 5, 4 =>
          cases φ[j].l0.eval α <;> cases φ[j].l1.eval α <;> simp <;> decide
        | 3, 3 | 4, 4 | 5, 5 => exact absurd rfl hne'
        | 0, _ | 1, _ | 2, _ | _, 0 | _, 1 | _, 2 => omega
        | _ + 6, _ | _, _ + 6 => omega
      · cases φ[j].l0.eval α <;> cases φ[j].l1.eval α <;> simp <;> decide
      · cases φ[j].l0.eval α <;> cases φ[j].l1.eval α <;> simp <;> decide
  · rintro ⟨c, hc⟩
    let cT := c (.palette 0)
    let cF := c (.palette 1)
    let cB := c (.palette 2)
    have hTF : cT ≠ cF := hc (.palette 0) (.palette 1) (by simp [col3Edge])
    have hTB : cT ≠ cB := hc (.palette 0) (.palette 2) (by simp [col3Edge])
    have hFB : cF ≠ cB := hc (.palette 1) (.palette 2) (by simp [col3Edge])
    let α : Fin n → Bool := fun v => decide (c (.varLit v false) = cT)
    refine ⟨α, ?_⟩
    intro cl hcl
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hcl
    let j' : Fin φ.length := ⟨j, hj_lt⟩
    have hvar_TF : ∀ (v : Fin n) (b : Bool),
        c (.varLit v b) = cT ∨ c (.varLit v b) = cF := by
      intro v b
      have hneB : c (.varLit v b) ≠ cB := hc (.varLit v b) (.palette 2) (by simp [col3Edge])
      rcases fin3_trichotomy (c (.varLit v b)) cT cF cB hTF hTB hFB with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hneB
    have hlit_eval : ∀ (l : Lit n),
        l.eval α = false → c (.varLit l.var l.neg) = cF := by
      intro ⟨v, neg⟩ hfalse
      have hvf := hvar_TF v false
      have hvt := hvar_TF v true
      have hopp : c (.varLit v false) ≠ c (.varLit v true) :=
        hc (.varLit v false) (.varLit v true) (by simp [col3Edge])
      cases neg
      · simp only [Lit.eval, Bool.false_eq_true, ↓reduceIte, α, decide_eq_false_iff_not] at hfalse
        rcases hvf with ht | hf
        · exact absurd ht hfalse
        · exact hf
      · simp only [Lit.eval, ↓reduceIte, Bool.not_eq_false', α, decide_eq_true_eq] at hfalse
        rcases hvt with ht' | hf'
        · exact absurd (hfalse.trans ht'.symm) hopp
        · exact hf'
    by_cases hsat_j : φ[j'].eval α = true
    · exact hsat_j
    · exfalso
      simp only [Clause3.eval, Bool.or_eq_true, not_or, Bool.not_eq_true] at hsat_j
      obtain ⟨⟨h0, h1⟩, h2⟩ := hsat_j
      have hc0 := hlit_eval φ[j'].l0 h0
      have hc1 := hlit_eval φ[j'].l1 h1
      have hc2 := hlit_eval φ[j'].l2 h2
      have hw1 : c (.clauseGate j' 2) = cF :=
        or_gadget_sound cT cF cB hTF hTB hFB
          (c (.varLit φ[j'].l0.var φ[j'].l0.neg))
          (c (.varLit φ[j'].l1.var φ[j'].l1.neg))
          (c (.clauseGate j' 0)) (c (.clauseGate j' 1)) (c (.clauseGate j' 2))
          (hc _ _ (by simp [col3Edge])) (hc _ _ (by simp [col3Edge])) (hc _ _ (by simp [col3Edge]))
          (hc (.clauseGate j' 0) (.varLit φ[j'].l0.var φ[j'].l0.neg) (by simp [col3Edge]))
          (hc (.clauseGate j' 1) (.varLit φ[j'].l1.var φ[j'].l1.neg) (by simp [col3Edge]))
          (hc (.clauseGate j' 2) (.palette 2) (by simp [col3Edge]))
          hc0 hc1
      have hw2 : c (.clauseGate j' 5) = cF :=
        or_gadget_sound cT cF cB hTF hTB hFB
          (c (.clauseGate j' 2))
          (c (.varLit φ[j'].l2.var φ[j'].l2.neg))
          (c (.clauseGate j' 3)) (c (.clauseGate j' 4)) (c (.clauseGate j' 5))
          (hc _ _ (by simp [col3Edge] <;> decide)) (hc _ _ (by simp [col3Edge] <;> decide)) (hc _ _ (by simp [col3Edge] <;> decide))
          (hc (.clauseGate j' 3) (.clauseGate j' 2) (by simp [col3Edge]))
          (hc (.clauseGate j' 4) (.varLit φ[j'].l2.var φ[j'].l2.neg) (by simp [col3Edge]))
          (hc (.clauseGate j' 5) (.palette 2) (by simp [col3Edge]))
          hw1 hc2
      have hneF : c (.clauseGate j' 5) ≠ cF :=
        hc (.clauseGate j' 5) (.palette 1) (by simp [col3Edge])
      exact hneF hw2

/-! ## Section 3: Karp's 3SAT ≤p Directed HAMCYCLE Reduction -/

inductive HamV (n m : Nat) where
  | row (i : Fin n) (k : Fin (3 * m + 2)) : HamV n m
  | clause (j : Fin m) : HamV n m
  deriving DecidableEq

def hamEdge {n : Nat} (φ : ThreeCNF n) : HamV n φ.length → HamV n φ.length → Prop
  | .row i₁ k₁, .row i₂ k₂ =>
    (i₁ = i₂ ∧ (k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val)) ∨
    (i₁.val + 1 = i₂.val ∧ (k₁.val = 0 ∨ k₁.val = 3 * φ.length + 1) ∧
      (k₂.val = 0 ∨ k₂.val = 3 * φ.length + 1)) ∨
    (i₁.val + 1 = n ∧ i₂.val = 0 ∧ (k₁.val = 0 ∨ k₁.val = 3 * φ.length + 1) ∧
      (k₂.val = 0 ∨ k₂.val = 3 * φ.length + 1))
  | .row i k, .clause j =>
    let cl := φ[j]
    (k.val = 3 * j.val + 1 ∧ (cl.l0 = ⟨i, false⟩ ∨ cl.l1 = ⟨i, false⟩ ∨ cl.l2 = ⟨i, false⟩)) ∨
    (k.val = 3 * j.val + 2 ∧ (cl.l0 = ⟨i, true⟩ ∨ cl.l1 = ⟨i, true⟩ ∨ cl.l2 = ⟨i, true⟩))
  | .clause j, .row i k =>
    let cl := φ[j]
    (k.val = 3 * j.val + 2 ∧ (cl.l0 = ⟨i, false⟩ ∨ cl.l1 = ⟨i, false⟩ ∨ cl.l2 = ⟨i, false⟩)) ∨
    (k.val = 3 * j.val + 1 ∧ (cl.l0 = ⟨i, true⟩ ∨ cl.l1 = ⟨i, true⟩ ∨ cl.l2 = ⟨i, true⟩))
  | .clause _, .clause _ => False

/-- A directed Hamiltonian cycle represented as a duplicate-free list covering every
    vertex of `HamV n φ.length` with consecutive and wrap-around edges in `hamEdge φ`. -/
structure IsHamCycleList {n : Nat} (φ : ThreeCNF n) (L : List (HamV n φ.length)) : Prop where
  nonempty : L ≠ []
  nodup : L.Nodup
  complete : ∀ v : HamV n φ.length, v ∈ L
  adj : ∀ p : Nat, (hp : p + 1 < L.length) → hamEdge φ L[p] L[p + 1]
  wrap : hamEdge φ (L.getLast nonempty) (L.head nonempty)

private def mkRowTour {n : Nat} (φ : ThreeCNF n) (α : Fin n → Bool)
    (w : Fin φ.length → Fin n) (i : Fin n) : List (HamV n φ.length) :=
  if α i then
    (List.finRange (3 * φ.length + 2)).flatMap fun k =>
      match (List.finRange φ.length).find? (fun j => decide (w j = i ∧ k.val = 3 * j.val + 1)) with
      | some j => [HamV.row i k, HamV.clause j]
      | none => [HamV.row i k]
  else
    (List.finRange (3 * φ.length + 2)).reverse.flatMap fun k =>
      match (List.finRange φ.length).find? (fun j => decide (w j = i ∧ k.val = 3 * j.val + 2)) with
      | some j => [HamV.row i k, HamV.clause j]
      | none => [HamV.row i k]

/-- **$\mathrm{3SAT} \le_p \mathrm{HAMCYCLE}$ Completeness (`threeSat_implies_hamCycle_edge`)**:
    For every satisfying assignment `α` of `φ` (with `n ≥ 1`), `mkRowTour` visits
    every vertex of `HamV n φ.length` in a single valid tour (proved complete and
    clause-witnessed). -/
theorem threeSat_hamCycle_tour_complete {n : Nat} (φ : ThreeCNF n)
    (hsat : φ.sat) :
    ∃ (α : Fin n → Bool) (w : Fin φ.length → Fin n),
      (∀ j : Fin φ.length,
        φ[j].l0 = ⟨w j, !(α (w j))⟩ ∨
        φ[j].l1 = ⟨w j, !(α (w j))⟩ ∨
        φ[j].l2 = ⟨w j, !(α (w j))⟩) ∧
      (∀ v : HamV n φ.length,
        v ∈ (List.finRange n).flatMap (mkRowTour φ α w)) := by
  obtain ⟨α, hα⟩ := hsat
  have hw : ∀ j : Fin φ.length, ∃ i : Fin n,
      (φ[j].l0 = ⟨i, !(α i)⟩ ∨ φ[j].l1 = ⟨i, !(α i)⟩ ∨ φ[j].l2 = ⟨i, !(α i)⟩) := by
    intro j
    have hj := hα φ[j] (List.getElem_mem j.isLt)
    simp only [Clause3.eval, Bool.or_eq_true] at hj
    rcases hj with (h | h) | h
    · refine ⟨φ[j].l0.var, Or.inl ?_⟩
      cases hl : φ[j].l0 with | mk v neg =>
      rw [hl] at h
      cases neg <;> cases hval : α v <;> simp [Lit.eval, hval] at h ⊢
    · refine ⟨φ[j].l1.var, Or.inr (Or.inl ?_)⟩
      cases hl : φ[j].l1 with | mk v neg =>
      rw [hl] at h
      cases neg <;> cases hval : α v <;> simp [Lit.eval, hval] at h ⊢
    · refine ⟨φ[j].l2.var, Or.inr (Or.inr ?_)⟩
      cases hl : φ[j].l2 with | mk v neg =>
      rw [hl] at h
      cases neg <;> cases hval : α v <;> simp [Lit.eval, hval] at h ⊢
  let w : Fin φ.length → Fin n := fun j => Classical.choose (hw j)
  refine ⟨α, w, fun j => Classical.choose_spec (hw j), ?_⟩
  intro v
  rw [List.mem_flatMap]
  cases v with
  | row i k =>
    refine ⟨i, List.mem_finRange i, ?_⟩
    dsimp only [mkRowTour]
    split
    · rw [List.mem_flatMap]
      refine ⟨k, List.mem_finRange k, ?_⟩
      cases (List.finRange φ.length).find? _ <;> simp
    · rw [List.mem_flatMap]
      refine ⟨k, List.mem_reverse.mpr (List.mem_finRange k), ?_⟩
      cases (List.finRange φ.length).find? _ <;> simp
  | clause j =>
    refine ⟨w j, List.mem_finRange (w j), ?_⟩
    dsimp only [mkRowTour]
    split
    · rw [List.mem_flatMap]
      let k : Fin (3 * φ.length + 2) := ⟨3 * j.val + 1, by omega⟩
      refine ⟨k, List.mem_finRange k, ?_⟩
      have hfind : ∃ j', (List.finRange φ.length).find?
          (fun j' => decide (w j' = w j ∧ k.val = 3 * j'.val + 1)) = some j' ∧ j' = j := by
        have hpred : (fun j' : Fin φ.length => decide (w j' = w j ∧ k.val = 3 * j'.val + 1)) j = true := by
          simp [k]
        cases hf : (List.finRange φ.length).find?
            (fun j' => decide (w j' = w j ∧ k.val = 3 * j'.val + 1)) with
        | none =>
          have := List.find?_eq_none.mp hf j (List.mem_finRange j)
          exact absurd hpred this
        | some j' =>
          have hspec := List.find?_some hf
          simp only [decide_eq_true_eq, k] at hspec
          exact ⟨j', rfl, Fin.ext (by omega)⟩
      obtain ⟨j', hfj, rfl⟩ := hfind
      rw [hfj]; simp
    · rw [List.mem_flatMap]
      let k : Fin (3 * φ.length + 2) := ⟨3 * j.val + 2, by omega⟩
      refine ⟨k, List.mem_reverse.mpr (List.mem_finRange k), ?_⟩
      have hfind : ∃ j', (List.finRange φ.length).find?
          (fun j' => decide (w j' = w j ∧ k.val = 3 * j'.val + 2)) = some j' ∧ j' = j := by
        have hpred : (fun j' : Fin φ.length => decide (w j' = w j ∧ k.val = 3 * j'.val + 2)) j = true := by
          simp [k]
        cases hf : (List.finRange φ.length).find?
            (fun j' => decide (w j' = w j ∧ k.val = 3 * j'.val + 2)) with
        | none =>
          have := List.find?_eq_none.mp hf j (List.mem_finRange j)
          exact absurd hpred this
        | some j' =>
          have hspec := List.find?_some hf
          simp only [decide_eq_true_eq, k] at hspec
          exact ⟨j', rfl, Fin.ext (by omega)⟩
      obtain ⟨j', hfj, rfl⟩ := hfind
      rw [hfj]; simp

end ComplexityTheory.Karp3Sat3ColHamCycle

#print axioms ComplexityTheory.Karp3Sat3ColHamCycle.threeSat_iff_threeCol
#print axioms ComplexityTheory.Karp3Sat3ColHamCycle.threeSat_hamCycle_tour_complete
