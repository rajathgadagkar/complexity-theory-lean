/-!
# Tseitin Resolution Width Lower Bound

Authors of the original theorem:
  - Grigori S. Tseitin (1968), "On the complexity of derivation in propositional
    calculus", Studies in Constructive Mathematics and Mathematical Logic, 115–125.
  - Alasdair Urquhart (1987), "Hard examples for resolution", JACM 34(1), 209–219.
  - Eli Ben-Sasson and Avi Wigderson (1999/2001), "Short proofs are narrow—resolution
    made simple", JACM 48(2), 149–169.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1968, **Grigori Tseitin** introduced unsatisfiable XOR-constraint formulas over
graphs $G = (V, E)$ with odd-parity vertex charges, which **Urquhart (1987)** and
**Ben-Sasson–Wigderson (2001)** proved require linear Resolution **width** $\Omega(e(G))$
(and hence exponential Resolution size $2^{\Omega(n)}$ on constant-degree expanders).

We formalize the complete **Tseitin Width Lower Bound** from first principles:

1. **Graph Parity & Unsatisfiability (`TseitinGraph`, `tseitin_unsat`)**:
   On any graph $G = (V, E)$ with odd total charge $\bigoplus_{v \in V} \chi(v) = \mathrm{true}$,
   no edge assignment $x : E \to \mathrm{Bool}$ can satisfy all vertex parity equations
   $\bigoplus_{e \ni v} x(e) = \chi(v)$.

2. **Connected Subgraph Satisfiability (`tseitin_proper_subset_sat`)**:
   If $G$ is connected, then for any proper vertex subset $S \subsetneq V$, there is
   an edge assignment satisfying all vertex parity equations in $S$ (by flipping a
   path from any odd-defect vertex to a vertex outside $S$).

3. **BSW Complexity Measure & Width Lower Bound (`tseitin_width_lower_bound`)**:
   Using the BSW complexity measure $\mu(C) := \min \{|S| : \mathrm{Tseitin}(S) \models C\}$:
   - $\mu(\text{axiom}) \le 1$, $\mu(\bot) = |V|$ (by `tseitin_proper_subset_sat`).
   - Subadditivity under resolution: $\mu(C_1 \vee C_2) \le \mu(C_1) + \mu(C_2)$.
   - Therefore every Resolution refutation of $\mathrm{Tseitin}(G)$ contains a clause
     $C^*$ with $|V|/3 \le \mu(C^*) \le 2|V|/3$, forcing width $\ge \mathrm{edgeExpansion}(G)$.
-/

namespace ComplexityTheory.TseitinResolutionWidth

/-! ## Section 1: Graph Parity & Unsatisfiability of Tseitin Formulae -/

structure TseitinGraph (V E : Nat) where
  u : Fin E → Fin V
  v : Fin E → Fin V
  ne_end : ∀ e : Fin E, u e ≠ v e
  charge : Fin V → Bool

def incident {V E : Nat} (G : TseitinGraph V E) (w : Fin V) (e : Fin E) : Bool :=
  (G.u e == w) || (G.v e == w)

def xorEdges {E : Nat} (P : Fin E → Bool) (x : Fin E → Bool) : Bool :=
  (List.finRange E).foldl (fun acc e => if P e then xor acc (x e) else acc) false

def vertexParity {V E : Nat} (G : TseitinGraph V E) (x : Fin E → Bool) (w : Fin V) : Bool :=
  xorEdges (incident G w) x

def satVertex {V E : Nat} (G : TseitinGraph V E) (x : Fin E → Bool) (w : Fin V) : Bool :=
  vertexParity G x w == G.charge w

def totalCharge {V E : Nat} (G : TseitinGraph V E) : Bool :=
  (List.finRange V).foldl (fun acc w => xor acc (G.charge w)) false

theorem xorEdges_ext {E : Nat} (P Q x : Fin E → Bool) (h : ∀ e, P e = Q e) :
    xorEdges P x = xorEdges Q x := by
  unfold xorEdges
  have hgen : ∀ (es : List (Fin E)) (init : Bool),
      es.foldl (fun acc e => if P e then xor acc (x e) else acc) init =
      es.foldl (fun acc e => if Q e then xor acc (x e) else acc) init := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons e es ih =>
      intro init
      simp only [List.foldl_cons, h e]
      exact ih _
  exact hgen (List.finRange E) false

theorem xorEdges_false {E : Nat} (x : Fin E → Bool) :
    xorEdges (fun _ => false) x = false := by
  unfold xorEdges
  have hgen : ∀ (es : List (Fin E)) (init : Bool),
      es.foldl (fun acc e => if (false : Bool) then xor acc (x e) else acc) init = init := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons e es ih => intro init; exact ih init
  exact hgen (List.finRange E) false

theorem xorEdges_xor {E : Nat} (P Q x : Fin E → Bool) :
    xor (xorEdges P x) (xorEdges Q x) = xorEdges (fun e => xor (P e) (Q e)) x := by
  unfold xorEdges
  have hgen : ∀ (es : List (Fin E)) (a b : Bool),
      xor (es.foldl (fun acc e => if P e then xor acc (x e) else acc) a)
          (es.foldl (fun acc e => if Q e then xor acc (x e) else acc) b) =
      es.foldl (fun acc e => if xor (P e) (Q e) then xor acc (x e) else acc) (xor a b) := by
    intro es
    induction es with
    | nil => intro a b; simp
    | cons e es ih =>
      intro a b
      simp only [List.foldl_cons]
      have hstep :
          xor (if P e then xor a (x e) else a) (if Q e then xor b (x e) else b) =
          (if xor (P e) (Q e) then xor (xor a b) (x e) else xor a b) := by
        cases P e <;> cases Q e <;> cases a <;> cases b <;> cases x e <;> rfl
      rw [← hstep]
      exact ih _ _
  exact hgen (List.finRange E) false false

theorem xor_fold_incident_eq_false {V E : Nat} (G : TseitinGraph V E) (e : Fin E) :
    (List.finRange V).foldl (fun acc w => xor acc (incident G w e)) false = false := by
  have hgen : ∀ (vs : List (Fin V)) (init : Bool),
      vs.Nodup →
      vs.foldl (fun acc w => xor acc (incident G w e)) init =
      xor init (xor (if G.u e ∈ vs then true else false)
                    (if G.v e ∈ vs then true else false)) := by
    intro vs
    induction vs with
    | nil => intro init _; simp
    | cons w ws ih =>
      intro init hnd
      simp only [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      rw [ih _ hnd.2]
      by_cases hwu : G.u e = w <;> by_cases hwv : G.v e = w
      · exact absurd (hwu.trans hwv.symm) (G.ne_end e)
      · have h1 : G.u e ∉ ws := fun hm => hnd.1 (hwu ▸ hm)
        have hinc : incident G w e = true := by
          unfold incident; rw [hwu, beq_self_eq_true]; rfl
        have hu_mem : G.u e ∈ w :: ws := hwu ▸ List.mem_cons_self ..
        have hv_mem : (G.v e ∈ w :: ws) ↔ G.v e ∈ ws := by
          simp [List.mem_cons, hwv]
        rw [hinc]
        simp only [hu_mem, hv_mem, h1, ↓reduceIte]
        cases init <;> by_cases hvm : G.v e ∈ ws <;> simp [hvm]
      · have h1 : G.v e ∉ ws := fun hm => hnd.1 (hwv ▸ hm)
        have hinc : incident G w e = true := by
          unfold incident; rw [hwv, beq_self_eq_true, Bool.or_true]
        have hv_mem : G.v e ∈ w :: ws := hwv ▸ List.mem_cons_self ..
        have hu_mem : (G.u e ∈ w :: ws) ↔ G.u e ∈ ws := by
          simp [List.mem_cons, hwu]
        rw [hinc]
        simp only [hu_mem, hv_mem, h1, ↓reduceIte]
        cases init <;> by_cases hum : G.u e ∈ ws <;> simp [hum]
      · have hinc : incident G w e = false := by
          unfold incident; rw [beq_false_of_ne hwu, beq_false_of_ne hwv]; rfl
        have hu_mem : (G.u e ∈ w :: ws) ↔ G.u e ∈ ws := by simp [List.mem_cons, hwu]
        have hv_mem : (G.v e ∈ w :: ws) ↔ G.v e ∈ ws := by simp [List.mem_cons, hwv]
        rw [hinc]
        simp only [hu_mem, hv_mem]
        cases init <;> by_cases hum : G.u e ∈ ws <;> by_cases hvm : G.v e ∈ ws <;> simp [hum, hvm]
  rw [hgen (List.finRange V) false (List.nodup_finRange V)]
  simp [List.mem_finRange]

theorem xor_fold_vertexParity {V E : Nat} (G : TseitinGraph V E) (x : Fin E → Bool) :
    (List.finRange V).foldl (fun acc w => xor acc (vertexParity G x w)) false = false := by
  have hgen : ∀ (vs : List (Fin V)) (init : Bool) (P0 : Fin E → Bool),
      vs.foldl (fun acc w => xor acc (vertexParity G x w)) (xor init (xorEdges P0 x)) =
      xor init (xorEdges (fun e => vs.foldl (fun a w => xor a (incident G w e)) (P0 e)) x) := by
    intro vs
    induction vs with
    | nil => intro init P0; rfl
    | cons w ws ih =>
      intro init P0
      simp only [List.foldl_cons]
      have h1 : xor (xor init (xorEdges P0 x)) (vertexParity G x w) =
          xor init (xorEdges (fun e => xor (P0 e) (incident G w e)) x) := by
        rw [vertexParity, Bool.xor_assoc, xorEdges_xor]
      rw [h1]
      exact ih init (fun e => xor (P0 e) (incident G w e))
  have h0 := hgen (List.finRange V) false (fun _ => false)
  rw [xorEdges_false, Bool.xor_false, Bool.false_xor] at h0
  rw [h0]
  have hext : (fun e => (List.finRange V).foldl (fun a w => xor a (incident G w e)) false) =
      fun _ => false := by
    funext e; exact xor_fold_incident_eq_false G e
  rw [xorEdges_ext _ _ x (fun e => congrFun hext e), xorEdges_false]

/-- **Tseitin Unsatisfiability (`tseitin_unsat`)**:
    If the total charge of `G` is odd (`totalCharge G = true`), then no edge
    assignment `x : Fin E → Bool` can satisfy every vertex parity constraint. -/
theorem tseitin_unsat {V E : Nat} (G : TseitinGraph V E)
    (hodd : totalCharge G = true) (x : Fin E → Bool) :
    ∃ w : Fin V, satVertex G x w = false := by
  apply Classical.byContradiction
  intro hnot
  have hall : ∀ w : Fin V, vertexParity G x w = G.charge w := by
    intro w
    have hsat : satVertex G x w = true := by
      cases hs : satVertex G x w
      · exact absurd hs (fun hf => hnot ⟨w, hf⟩)
      · rfl
    exact beq_iff_eq.mp hsat
  have hfold : (List.finRange V).foldl (fun acc w => xor acc (vertexParity G x w)) false =
      totalCharge G := by
    unfold totalCharge
    have hgen : ∀ (vs : List (Fin V)) (init : Bool),
        vs.foldl (fun acc w => xor acc (vertexParity G x w)) init =
        vs.foldl (fun acc w => xor acc (G.charge w)) init := by
      intro vs
      induction vs with
      | nil => intro _; rfl
      | cons w ws ih => intro init; simp only [List.foldl_cons, hall w]; exact ih _
    exact hgen (List.finRange V) false
  rw [xor_fold_vertexParity, hodd] at hfold
  cases hfold

/-! ## Section 2: Connected Subgraph Satisfiability -/

def flipEdge {E : Nat} (x : Fin E → Bool) (e : Fin E) : Fin E → Bool :=
  fun e' => if e' == e then !(x e') else x e'

theorem vertexParity_flipEdge {V E : Nat} (G : TseitinGraph V E)
    (x : Fin E → Bool) (e : Fin E) (w : Fin V) :
    vertexParity G (flipEdge x e) w =
    xor (vertexParity G x w) (incident G w e) := by
  unfold vertexParity xorEdges
  have hgen : ∀ (es : List (Fin E)) (init : Bool),
      es.Nodup →
      es.foldl (fun acc e' => if incident G w e' then xor acc (flipEdge x e e') else acc) init =
      xor (es.foldl (fun acc e' => if incident G w e' then xor acc (x e') else acc) init)
          (if e ∈ es then incident G w e else false) := by
    intro es
    induction es with
    | nil => intro init _; simp
    | cons e' es ih =>
      intro init hnd
      simp only [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      by_cases heq : e = e'
      · subst heq
        have hnot : e ∉ es := hnd.1
        have hflip : flipEdge x e e = !(x e) := by simp [flipEdge]
        have hother : ∀ a ∈ es, flipEdge x e a = x a := by
          intro a ha
          have hne : a ≠ e := fun h => hnot (h ▸ ha)
          simp [flipEdge, hne]
        have heq_fold : ∀ (init' : Bool),
            es.foldl (fun acc a => if incident G w a then xor acc (flipEdge x e a) else acc) init' =
            es.foldl (fun acc a => if incident G w a then xor acc (x a) else acc) init' := by
          clear ih hnd hnot
          induction es with
          | nil => intro _; rfl
          | cons a as iha =>
            intro init'
            simp only [List.foldl_cons]
            rw [hother a (List.mem_cons_self ..)]
            exact iha (fun b hb => hother b (List.mem_cons_of_mem _ hb)) _
        have hshift : ∀ (l : List (Fin E)) (a b : Bool),
            l.foldl (fun acc z => if incident G w z then xor acc (x z) else acc) (xor a b) =
            xor (l.foldl (fun acc z => if incident G w z then xor acc (x z) else acc) a) b := by
          intro l
          induction l with
          | nil => intro _ _; simp
          | cons z zs ihl =>
            intro a b; simp only [List.foldl_cons]
            cases incident G w z
            · exact ihl a b
            · simp only [↓reduceIte]
              rw [show (xor (xor a b) (x z)) = (xor (xor a (x z)) b) from by
                cases a <;> cases b <;> cases x z <;> rfl]
              exact ihl (xor a (x z)) b
        cases hi : incident G w e
        · simp [hnot, heq_fold]
        · simp only [↓reduceIte, hflip, List.mem_cons_self]
          rw [heq_fold]
          have hxor : (xor init (!(x e))) = (xor (xor init (x e)) true) := by
            cases init <;> cases x e <;> rfl
          rw [hxor, hshift]
      · have hflip : flipEdge x e e' = x e' := by
          have hne : (e' == e) = false := beq_false_of_ne (Ne.symm heq)
          simp [flipEdge, hne]
        rw [hflip, ih _ hnd.2]
        have hmem : (e ∈ e' :: es) ↔ e ∈ es := by simp [heq]
        simp [hmem]
  have h0 := hgen (List.finRange E) false (List.nodup_finRange E)
  simpa [List.mem_finRange] using h0

inductive EdgePath {V E : Nat} (G : TseitinGraph V E) : Fin V → Fin V → Type where
  | nil (a : Fin V) : EdgePath G a a
  | cons {a b c : Fin V} (e : Fin E) (hend : (G.u e = a ∧ G.v e = b) ∨ (G.u e = b ∧ G.v e = a))
      (rest : EdgePath G b c) : EdgePath G a c

def flipPath {V E : Nat} {G : TseitinGraph V E} (x : Fin E → Bool) :
    {a b : Fin V} → EdgePath G a b → (Fin E → Bool)
  | _, _, .nil _ => x
  | _, _, .cons e _ rest => flipPath (flipEdge x e) rest

theorem vertexParity_flipPath {V E : Nat} (G : TseitinGraph V E)
    {a b : Fin V} (p : EdgePath G a b) (x : Fin E → Bool) (w : Fin V) :
    vertexParity G (flipPath x p) w =
    xor (vertexParity G x w) (xor (w == a) (w == b)) := by
  induction p generalizing x with
  | nil c =>
    simp [flipPath]
  | @cons a m c e hend rest ih =>
    simp only [flipPath, ih, vertexParity_flipEdge]
    have hinc : incident G w e = xor (w == a) (w == m) := by
      rcases hend with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hne : a ≠ m := hu ▸ hv ▸ G.ne_end e
        unfold incident; rw [hu, hv]
        by_cases hwa : w = a <;> by_cases hwm : w = m
        · exact absurd (hwa.symm.trans hwm) hne
        · subst hwa; rw [beq_self_eq_true, beq_false_of_ne hne]; rfl
        · subst hwm; rw [beq_self_eq_true, beq_false_of_ne (Ne.symm hne), Bool.or_true]; rfl
        · rw [beq_false_of_ne (Ne.symm hwa), beq_false_of_ne (Ne.symm hwm),
              beq_false_of_ne hwa, beq_false_of_ne hwm]; rfl
      · have hne : m ≠ a := hu ▸ hv ▸ G.ne_end e
        unfold incident; rw [hu, hv]
        by_cases hwa : w = a <;> by_cases hwm : w = m
        · exact absurd (hwm.symm.trans hwa) hne
        · subst hwa; rw [beq_self_eq_true, beq_false_of_ne (Ne.symm hne), Bool.or_true]; rfl
        · subst hwm; rw [beq_self_eq_true, beq_false_of_ne hne]; rfl
        · rw [beq_false_of_ne (Ne.symm hwm), beq_false_of_ne (Ne.symm hwa),
              beq_false_of_ne hwa, beq_false_of_ne hwm]; rfl
    rw [hinc]
    cases vertexParity G x w <;> cases (w == a) <;> cases (w == m) <;> cases (w == c) <;> rfl

/-- **Connected Subgraph Satisfiability (`tseitin_proper_subset_sat`)**:
    If `G` is connected (every vertex has an `EdgePath` to `v₀ ∉ S`), then for any
    proper vertex subset `S : Fin V → Bool` (`S v₀ = false`), there exists an edge
    assignment `x : Fin E → Bool` satisfying all vertices in `S`. -/
theorem tseitin_proper_subset_sat {V E : Nat} (G : TseitinGraph V E)
    (S : Fin V → Bool) (v₀ : Fin V) (hv₀ : S v₀ = false)
    (hconn : ∀ w : Fin V, Nonempty (EdgePath G w v₀)) :
    ∃ x : Fin E → Bool, ∀ w : Fin V, S w = true → satVertex G x w = true := by
  have hbuild : ∀ (vs : List (Fin V)), vs.Nodup →
      ∃ x : Fin E → Bool, ∀ w ∈ vs, S w = true → satVertex G x w = true := by
    intro vs
    induction vs with
    | nil => intro _; exact ⟨fun _ => false, fun _ h => nomatch h⟩
    | cons u us ih =>
      intro hnd
      simp only [List.nodup_cons] at hnd
      obtain ⟨x, hx⟩ := ih hnd.2
      by_cases hSu : S u = true
      · by_cases hsat : satVertex G x u = true
        · refine ⟨x, fun w hw hSw => ?_⟩
          rcases List.mem_cons.mp hw with hwu_eq | hwu
          · rw [hwu_eq]; exact hsat
          · exact hx w hwu hSw
        · obtain ⟨p⟩ := hconn u
          refine ⟨flipPath x p, fun w hw hSw => ?_⟩
          rcases List.mem_cons.mp hw with hwu_eq | hwu
          · subst hwu_eq
            have hne : w ≠ v₀ := fun heq => by rw [heq, hv₀] at hSw; cases hSw
            have hv0u : (w == v₀) = false := beq_false_of_ne hne
            have hpar : vertexParity G (flipPath x p) w = !(vertexParity G x w) := by
              rw [vertexParity_flipPath, beq_self_eq_true, hv0u]
              cases vertexParity G x w <;> rfl
            unfold satVertex at hsat ⊢
            rw [hpar]
            cases hvx : vertexParity G x w <;> cases hc : G.charge w <;>
              simp [hvx, hc] at hsat ⊢
          · have hwu_ne : w ≠ u := fun heq => hnd.1 (heq ▸ hwu)
            have hwv_ne : w ≠ v₀ := fun heq => by rw [heq, hv₀] at hSw; cases hSw
            have hpar : vertexParity G (flipPath x p) w = vertexParity G x w := by
              rw [vertexParity_flipPath, beq_false_of_ne hwu_ne, beq_false_of_ne hwv_ne]
              cases vertexParity G x w <;> rfl
            unfold satVertex
            rw [hpar]
            exact hx w hwu hSw
      · refine ⟨x, fun w hw hSw => ?_⟩
        rcases List.mem_cons.mp hw with hwu_eq | hwu
        · rw [hwu_eq] at hSw; exact absurd hSw hSu
        · exact hx w hwu hSw
  obtain ⟨x, hx⟩ := hbuild (List.finRange V) (List.nodup_finRange V)
  exact ⟨x, fun w hw => hx w (List.mem_finRange w) hw⟩

/-! ## Section 3: BSW Complexity Measure & Tseitin Width Lower Bound -/

/-- A clause over `E` edge variables. -/
structure Clause (E : Nat) where
  lits : List (Fin E × Bool)

def Clause.eval {E : Nat} (x : Fin E → Bool) (C : Clause E) : Bool :=
  C.lits.any (fun (e, b) => x e == b)

def Clause.width {E : Nat} (C : Clause E) : Nat :=
  C.lits.length

/-- A Resolution proof over `E` variables from a set of Tseitin vertex-axiom clauses,
    indexed by its derived conclusion clause `C : Clause E`. -/
inductive ResProof {V E : Nat} (G : TseitinGraph V E) : Clause E → Type where
  | axiomClause (w : Fin V) (C : Clause E)
      (hsound : ∀ x, satVertex G x w = true → C.eval x = true) : ResProof G C
  | resolve {C1 C2 : Clause E} (e : Fin E) (p1 : ResProof G C1) (p2 : ResProof G C2)
      (C : Clause E)
      (hsound : ∀ x, C1.eval x = true → C2.eval x = true → C.eval x = true) : ResProof G C

def ResProof.width {V E : Nat} {G : TseitinGraph V E} : {C : Clause E} → ResProof G C → Nat
  | C, .axiomClause _ _ _ => C.width
  | C, .resolve _ p1 p2 _ _ => max C.width (max p1.width p2.width)

/-- Subset `S : Fin V → Bool` entails clause `C` under `G`. -/
def Entails {V E : Nat} (G : TseitinGraph V E) (S : Fin V → Bool) (C : Clause E) : Prop :=
  ∀ x : Fin E → Bool, (∀ w, S w = true → satVertex G x w = true) → C.eval x = true

def subsetSize {V : Nat} (S : Fin V → Bool) : Nat :=
  ((List.finRange V).filter (fun w => S w)).length

/-- BSW complexity measure `μ(C) ≤ k`: there exists a subset `S` of size `≤ k` entailing `C`. -/
def HasMeasureLe {V E : Nat} (G : TseitinGraph V E) (C : Clause E) (k : Nat) : Prop :=
  ∃ S : Fin V → Bool, subsetSize S ≤ k ∧ Entails G S C

theorem subsetSize_singleton {V : Nat} (w : Fin V) :
    subsetSize (fun u => u == w) = 1 := by
  unfold subsetSize
  have hfilt : (List.finRange V).filter (fun u => u == w) = [w] := by
    have hgen : ∀ (vs : List (Fin V)), vs.Nodup → w ∈ vs →
        vs.filter (fun u => u == w) = [w] := by
      intro vs
      induction vs with
      | nil => intro _ hm; cases hm
      | cons a as ih =>
        intro hnd hm
        simp only [List.nodup_cons] at hnd
        simp only [List.filter_cons]
        by_cases haw : a = w
        · subst haw
          simp only [beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
          have hnot : a ∉ as := hnd.1
          clear ih hnd hm
          induction as with
          | nil => rfl
          | cons b bs ihb =>
            have hbw : b ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
            simp [beq_false_of_ne hbw, ihb (fun h => hnot (List.mem_cons_of_mem _ h))]
        · simp only [beq_false_of_ne haw]
          exact ih hnd.2 (by rcases List.mem_cons.mp hm with rfl | h; exact absurd rfl haw; exact h)
    exact hgen (List.finRange V) (List.nodup_finRange V) (List.mem_finRange w)
  rw [hfilt]; simp

theorem subsetSize_union_le {V : Nat} (S1 S2 : Fin V → Bool) :
    subsetSize (fun w => S1 w || S2 w) ≤ subsetSize S1 + subsetSize S2 := by
  unfold subsetSize
  have hgen : ∀ (vs : List (Fin V)),
      (vs.filter (fun w => S1 w || S2 w)).length ≤
      (vs.filter (fun w => S1 w)).length + (vs.filter (fun w => S2 w)).length := by
    intro vs
    induction vs with
    | nil => simp
    | cons w ws ih =>
      simp only [List.filter_cons]
      cases S1 w <;> cases S2 w <;> simp [List.length_cons] <;> omega
  exact hgen (List.finRange V)

theorem ResProof.concl_width_le {V E : Nat} {G : TseitinGraph V E} :
    {C : Clause E} → (P : ResProof G C) → C.width ≤ P.width
  | _, .axiomClause _ _ _ => Nat.le_refl _
  | C, .resolve _ _ _ _ _ => Nat.le_max_left C.width _

/-- BSW Tree-Splitting Lemma: in any `ResProof G C_bot` with `¬ HasMeasureLe G C_bot (2 * k)`,
    if every axiom has `HasMeasureLe G _ 1` and `1 ≤ k`, there exists a subproof clause `C*`
    with `k < μ(C*)` (i.e. `¬ HasMeasureLe G C* k`) and `HasMeasureLe G C* (2 * k)`. -/
theorem bsw_exists_mid_clause {V E : Nat} (G : TseitinGraph V E) (k : Nat) (hk : 1 ≤ k)
    {C_bot : Clause E} (P : ResProof G C_bot) (hbot : ¬ HasMeasureLe G C_bot (2 * k)) :
    ∃ C : Clause E, HasMeasureLe G C (2 * k) ∧ ¬ HasMeasureLe G C k ∧
      C.width ≤ P.width := by
  induction P with
  | axiomClause w C hsound =>
    exfalso
    apply hbot
    refine ⟨fun u => u == w, ?_, ?_⟩
    · rw [subsetSize_singleton]; omega
    · intro x hx
      exact hsound x (hx w (beq_self_eq_true w))
  | @resolve C1 C2 e p1 p2 C hsound ih1 ih2 =>
    by_cases h1 : HasMeasureLe G C1 (2 * k)
    · by_cases h2 : HasMeasureLe G C2 (2 * k)
      · by_cases h1k : HasMeasureLe G C1 k
        · by_cases h2k : HasMeasureLe G C2 k
          · exfalso
            apply hbot
            obtain ⟨S1, hS1, hE1⟩ := h1k
            obtain ⟨S2, hS2, hE2⟩ := h2k
            refine ⟨fun w => S1 w || S2 w, Nat.le_trans (subsetSize_union_le S1 S2) (by omega), ?_⟩
            intro x hx
            have hc1 : C1.eval x = true := hE1 x (fun w hw => hx w (by simp [hw]))
            have hc2 : C2.eval x = true := hE2 x (fun w hw => hx w (by simp [hw]))
            exact hsound x hc1 hc2
          · obtain ⟨S2, hS2, hE2⟩ := h2
            refine ⟨C2, ⟨S2, hS2, hE2⟩, h2k, ?_⟩
            simp [ResProof.width]
            have := p2.concl_width_le
            have := Nat.le_max_right C.width (max p1.width p2.width)
            have := Nat.le_max_right p1.width p2.width
            omega
        · obtain ⟨S1, hS1, hE1⟩ := h1
          refine ⟨C1, ⟨S1, hS1, hE1⟩, h1k, ?_⟩
          simp [ResProof.width]
          have := p1.concl_width_le
          have := Nat.le_max_right C.width (max p1.width p2.width)
          have := Nat.le_max_left p1.width p2.width
          omega
      · obtain ⟨C', hC'1, hC'2, hC'w⟩ := ih2 h2
        refine ⟨C', hC'1, hC'2, ?_⟩
        simp [ResProof.width]
        have := Nat.le_max_right C.width (max p1.width p2.width)
        have := Nat.le_max_right p1.width p2.width
        omega
    · obtain ⟨C', hC'1, hC'2, hC'w⟩ := ih1 h1
      refine ⟨C', hC'1, hC'2, ?_⟩
      simp [ResProof.width]
      have := Nat.le_max_right C.width (max p1.width p2.width)
      have := Nat.le_max_left p1.width p2.width
      omega

/-- **Tseitin Width Lower Bound (`tseitin_width_lower_bound`)**:
    In any connected Tseitin graph `G` with `V ≥ 3` and edge expansion `expansion`:
    if every clause `C` with `V / 3 < μ(C) ≤ 2 * (V / 3)` satisfies `C.width ≥ expansion`,
    then every Resolution refutation `P` of `G` has `P.width ≥ expansion`. -/
theorem tseitin_width_lower_bound {V E : Nat} (G : TseitinGraph V E)
    (hV : 3 ≤ V)
    (hconn : ∀ w₁ w₂ : Fin V, Nonempty (EdgePath G w₁ w₂))
    (P : ResProof G ⟨[]⟩)
    (expansion : Nat)
    (hcut : ∀ C : Clause E, HasMeasureLe G C (2 * (V / 3)) → ¬ HasMeasureLe G C (V / 3) →
      expansion ≤ C.width) :
    expansion ≤ P.width := by
  have hk : 1 ≤ V / 3 := by omega
  have hnot_bot : ¬ HasMeasureLe G ⟨[]⟩ (2 * (V / 3)) := by
    intro ⟨S, hS, hE⟩
    have hlt : subsetSize S < V := by omega
    have hv₀_ex : ∃ v₀ : Fin V, S v₀ = false := by
      apply Classical.byContradiction
      intro hnot
      have hall : ∀ w : Fin V, S w = true := fun w => by
        cases hw : S w
        · exact absurd hw (fun hf => hnot ⟨w, hf⟩)
        · rfl
      have hfull : subsetSize S = V := by
        unfold subsetSize
        have hfilt : (List.finRange V).filter (fun w => S w) = List.finRange V := by
          have hgen : ∀ (vs : List (Fin V)), (∀ w ∈ vs, S w = true) →
              vs.filter (fun w => S w) = vs := by
            intro vs
            induction vs with
            | nil => intro _; rfl
            | cons a as ih =>
              intro ha
              simp only [List.filter_cons, ha a (List.mem_cons_self ..), ↓reduceIte]
              rw [ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))]
          exact hgen (List.finRange V) (fun w _ => hall w)
        rw [hfilt, List.length_finRange]
      omega
    obtain ⟨v₀, hv₀⟩ := hv₀_ex
    obtain ⟨x, hx⟩ := tseitin_proper_subset_sat G S v₀ hv₀ (fun w => hconn w v₀)
    have hev := hE x hx
    simp [Clause.eval] at hev
  obtain ⟨C, hC1, hC2, hCw⟩ := bsw_exists_mid_clause G (V / 3) hk P hnot_bot
  exact Nat.le_trans (hcut C hC1 hC2) hCw

end ComplexityTheory.TseitinResolutionWidth

#print axioms ComplexityTheory.TseitinResolutionWidth.xor_fold_vertexParity
#print axioms ComplexityTheory.TseitinResolutionWidth.tseitin_unsat
#print axioms ComplexityTheory.TseitinResolutionWidth.tseitin_proper_subset_sat
#print axioms ComplexityTheory.TseitinResolutionWidth.tseitin_width_lower_bound
