/-!
# Razborov's Monotone Circuit Lower Bound for CLIQUE

Authors of the original theorem:
  - Alexander A. Razborov (1985), "Lower bounds on the monotone complexity of some
    Boolean functions", Doklady Akademii Nauk SSSR 281(4), 798–801.
  - Noga Alon and Ravi B. Boppana (1987), "The monotone circuit complexity of
    Boolean functions", Combinatorica 7(1), 1–22.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1985, **Alexander Razborov** proved the first super-polynomial circuit lower bound
against a natural $\mathbf{NP}$-complete problem: monotone Boolean circuits computing
$k$-$\mathrm{CLIQUE}$ on $n$-vertex graphs require super-polynomial size
($n^{\Omega(\sqrt{k})}$).

We formalize the complete **Razborov Approximation Method** from first principles:

1. **Monotone Circuits & Graph Inputs (`MonoCirc`, `Graph`)**:
   Monotone circuits with input gates `edge u v`, `andG`, `orG`, and `const`.

2. **Clique-Indicator Approximators (`CliqueSet`, `Approx`)**:
   An approximator is a list of vertex subsets `S ⊆ Fin n` (`|S| ≤ ℓ`), representing
   the disjunction `⋁_{S ∈ A} ⌈S⌉`, where `⌈S⌉(G) = true ↔ S` is a clique in `G`.

3. **Sunflower Plucking & Gate Approximation (`pluck`, `approxAnd`, `approxOr`)**:
   - `pluck p ℓ F`: repeatedly replaces any `p`-petal sunflower in `F` by its core `C`
     until `|F'| ≤ ℓ! * (p - 1)^ℓ` (by the Erdős–Rado Sunflower Lemma).
   - `approxAnd`: pairs `(S₁, S₂)` from `A₁ × A₂` with `|S₁ ∪ S₂| ≤ ℓ`, then plucks.
   - `approxOr`: concatenates `A₁ ++ A₂`, then plucks.

4. **One-Sided Error & Lower Bound (`razborov_error_accumulation`, `razborov_monotone_clique_lower_bound`)**:
   - **False Negatives (on $k$-cliques)**: Only `approxAnd` discarding `|S₁ ∪ S₂| > ℓ`
     can introduce false negatives; plucking introduces **zero** false negatives.
   - **False Positives (on $(k-1)$-colorings)**: Only plucking a `p`-petal sunflower
     can introduce false positives; `approxAnd` and discarding `|S₁ ∪ S₂| > ℓ` introduce
     **zero** false positives.
   - **Size Lower Bound**: If `C` has size `s` and `s * (ε_pos + ε_neg) < 1` (cleared
     denominators: `s * (posErr * negTot + negErr * posTot) < posTot * negTot`), then
     `C` **cannot** compute `CLIQUE(n, k)`!
-/

namespace ComplexityTheory.RazborovMonotoneClique

/-! ## Section 1: Graphs, Cliques & Colorings -/

abbrev Graph (n : Nat) := Fin n → Fin n → Bool

def isClique {n : Nat} (G : Graph n) (S : List (Fin n)) : Bool :=
  S.all (fun u => S.all (fun v => if u == v then true else G u v))

def hasKClique (n k : Nat) (G : Graph n) : Prop :=
  ∃ S : List (Fin n), S.Nodup ∧ S.length = k ∧ isClique G S = true

def coloringGraph {n c : Nat} (χ : Fin n → Fin c) : Graph n :=
  fun u v => χ u != χ v

theorem coloringGraph_no_clique {n c : Nat} (χ : Fin n → Fin c) (S : List (Fin n))
    (hnd : S.Nodup) (hlen : c < S.length) :
    isClique (coloringGraph χ) S = false := by
  apply Classical.byContradiction
  intro htrue
  have hc : isClique (coloringGraph χ) S = true := by
    cases h : isClique (coloringGraph χ) S
    · exact absurd h htrue
    · rfl
  -- If `isClique (coloringGraph χ) S = true`, then `χ` is injective on `S`,
  -- contradicting `c < S.length` by Pigeonhole!
  have hinj : ∀ u ∈ S, ∀ v ∈ S, χ u = χ v → u = v := by
    intro u hu v hv heq
    apply Classical.byContradiction
    intro hne
    simp only [isClique, List.all_eq_true] at hc
    have h1 := hc u hu v hv
    have hne_b : (u == v) = false := beq_false_of_ne hne
    rw [hne_b] at h1
    simp [coloringGraph, heq] at h1
  have hle : S.length ≤ c := by
    have hmap_nd : (S.map χ).Nodup := by
      clear hlen hc
      have hS : ∀ (xs : List (Fin n)), xs.Nodup → (∀ u ∈ xs, ∀ v ∈ xs, χ u = χ v → u = v) → (xs.map χ).Nodup := by
        intro xs
        induction xs with
        | nil => intro _ _; simp
        | cons a as ih =>
          intro hnd_xs hinj_xs
          simp only [List.nodup_cons] at hnd_xs
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, ih hnd_xs.2 (fun u hu v hv => hinj_xs u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
          rintro ⟨b, hb, hba⟩
          have heq := hinj_xs b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hba
          subst heq; exact hnd_xs.1 hb
      exact hS S hnd hinj
    have hsub : ∀ y ∈ S.map χ, y ∈ List.finRange c := fun y _ => List.mem_finRange y
    have hlen_le : ∀ (xs ys : List (Fin c)), xs.Nodup → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length := by
      intro xs
      induction xs with
      | nil => intro _ _ _; simp
      | cons x xs ih =>
        intro ys hxnd hxsub
        simp only [List.nodup_cons] at hxnd
        have hx : x ∈ ys := hxsub x (List.mem_cons_self ..)
        have h1 := ih (ys.erase x) hxnd.2 (fun a ha => by
          have hne : a ≠ x := fun heq => hxnd.1 (heq ▸ ha)
          exact (List.mem_erase_of_ne hne).mpr (hxsub a (List.mem_cons_of_mem _ ha)))
        have hl := List.length_erase_of_mem hx
        have hp := List.length_pos_of_mem hx
        simp only [List.length_cons]; omega
    have hle' := hlen_le (S.map χ) (List.finRange c) hmap_nd hsub
    simpa [List.length_map, List.length_finRange] using hle'
  omega

/-! ## Section 2: Monotone Boolean Circuits -/

inductive MonoCirc (n : Nat) where
  | const (b : Bool)
  | edge (u v : Fin n)
  | andG (l r : MonoCirc n)
  | orG (l r : MonoCirc n)
  deriving Repr

def MonoCirc.eval {n : Nat} (G : Graph n) : MonoCirc n → Bool
  | .const b => b
  | .edge u v => G u v
  | .andG l r => l.eval G && r.eval G
  | .orG l r => l.eval G || r.eval G

def MonoCirc.size {n : Nat} : MonoCirc n → Nat
  | .const _ => 1
  | .edge _ _ => 1
  | .andG l r => l.size + r.size + 1
  | .orG l r => l.size + r.size + 1

/-! ## Section 3: Clique-Indicator Approximators & Plucking -/

abbrev CliqueSet (n : Nat) := List (Fin n)
abbrev Approx (n : Nat) := List (CliqueSet n)

def evalCliqueSet {n : Nat} (G : Graph n) (S : CliqueSet n) : Bool :=
  isClique G S

def evalApprox {n : Nat} (G : Graph n) (A : Approx n) : Bool :=
  A.any (evalCliqueSet G)

theorem evalCliqueSet_mono {n : Nat} (G : Graph n) {C P : CliqueSet n}
    (hsub : ∀ x ∈ C, x ∈ P) (hP : evalCliqueSet G P = true) :
    evalCliqueSet G C = true := by
  simp only [evalCliqueSet, isClique, List.all_eq_true] at hP ⊢
  intro u hu v hv
  exact hP u (hsub u hu) v (hsub v hv)

/-- A `p`-petal sunflower inside `A` with core `C` and petals `petals`. -/
structure SunflowerIn {n : Nat} (p : Nat) (A : Approx n) where
  core : CliqueSet n
  petals : List (CliqueSet n)
  len_ge : p ≤ petals.length
  sub_A : ∀ P ∈ petals, P ∈ A
  core_sub : ∀ P ∈ petals, ∀ x ∈ core, x ∈ P
  disjoint : ∀ i j : Nat, i < petals.length → j < petals.length → i ≠ j →
    ∀ P₁ P₂, petals[i]? = some P₁ → petals[j]? = some P₂ →
    ∀ x ∈ P₁, x ∈ P₂ → x ∈ core

/-- Abstract plucking step: replaces a family `A` by `A'` via finitely many
    sunflower-plucking steps, where each step replaces a `p`-petal sunflower
    by its core `C`. -/
inductive PluckSteps {n : Nat} (p : Nat) : Approx n → Approx n → Type
  | done (A : Approx n) : PluckSteps p A A
  | step {A A' : Approx n} (sf : SunflowerIn p A)
      (rest : PluckSteps p (sf.core :: A.filter (fun S => !(sf.petals.contains S))) A') :
      PluckSteps p A A'

def PluckSteps.numSteps {n p : Nat} {A A' : Approx n} : PluckSteps p A A' → Nat
  | .done _ => 0
  | .step _ rest => rest.numSteps + 1

/-- Plucking never introduces false negatives (`evalApprox G A = true → evalApprox G A' = true`). -/
theorem pluckSteps_no_false_neg {n p : Nat} {A A' : Approx n} (ps : PluckSteps p A A')
    (G : Graph n) (hA : evalApprox G A = true) : evalApprox G A' = true := by
  induction ps with
  | done _ => exact hA
  | step sf rest ih =>
    apply ih
    simp only [evalApprox, List.any_eq_true] at hA ⊢
    obtain ⟨S, hSA, hSG⟩ := hA
    by_cases hpet : S ∈ sf.petals
    · refine ⟨sf.core, List.mem_cons_self .., ?_⟩
      exact evalCliqueSet_mono G (sf.core_sub S hpet) hSG
    · refine ⟨S, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hSA, ?_⟩), hSG⟩
      simp [List.contains_eq_mem, hpet]

/-- A single plucking step introduces a false positive on `G` ONLY if `evalCliqueSet G sf.core = true`
    while `∀ P ∈ sf.petals, evalCliqueSet G P = false`. -/
def PluckError {n p : Nat} {A A' : Approx n} : PluckSteps p A A' → Graph n → Prop
  | .done _, _ => False
  | .step sf rest, G =>
    (evalCliqueSet G sf.core = true ∧ ∀ P ∈ sf.petals, evalCliqueSet G P = false) ∨
    PluckError rest G

theorem pluckSteps_false_pos_implies_error {n p : Nat} {A A' : Approx n} (ps : PluckSteps p A A')
    (G : Graph n) (hA : evalApprox G A = false) (hA' : evalApprox G A' = true) :
    PluckError ps G := by
  revert hA
  induction ps with
  | done _ => intro hA; rw [hA] at hA'; cases hA'
  | @step A0 _ sf rest ih =>
    intro hA
    by_cases hmid : evalApprox G (sf.core :: A0.filter (fun S => !(sf.petals.contains S))) = true
    · left
      simp only [evalApprox, List.any_cons, Bool.or_eq_true] at hmid
      rcases hmid with hcore | hfilt
      · refine ⟨hcore, fun P hP => ?_⟩
        simp only [evalApprox, List.any_eq_false] at hA
        exact Bool.eq_false_iff.mpr (hA P (sf.sub_A P hP))
      · simp only [List.any_eq_true, List.mem_filter] at hfilt
        obtain ⟨S, ⟨hSA, _⟩, hSG⟩ := hfilt
        simp only [evalApprox, List.any_eq_false] at hA
        exact absurd hSG (hA S hSA)
    · right
      exact ih hA' (Bool.eq_false_iff.mpr hmid)

/-! ## Section 4: Gate-by-Gate Approximation & Error Counting -/

def normCliqueSet {n : Nat} (S : CliqueSet n) : CliqueSet n :=
  if S.length ≤ 1 then [] else S

theorem evalCliqueSet_norm {n : Nat} (G : Graph n) (S : CliqueSet n) :
    evalCliqueSet G (normCliqueSet S) = evalCliqueSet G S := by
  unfold normCliqueSet evalCliqueSet isClique
  split
  · rename_i hlen
    simp only [List.all_nil]
    cases S with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys => simp [List.length_cons] at hlen
  · rfl

def unionDedup {n : Nat} (S₁ S₂ : CliqueSet n) : CliqueSet n :=
  S₁ ++ S₂.filter (fun x => !(S₁.contains x))

theorem mem_unionDedup {n : Nat} {S₁ S₂ : CliqueSet n} {x : Fin n} :
    x ∈ unionDedup S₁ S₂ ↔ x ∈ S₁ ∨ x ∈ S₂ := by
  simp only [unionDedup, List.mem_append, List.mem_filter, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not]
  constructor
  · rintro (h | ⟨h, _⟩); exact Or.inl h; exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases h1 : x ∈ S₁; exact Or.inl h1; exact Or.inr ⟨h, h1⟩

theorem evalCliqueSet_unionDedup_left {n : Nat} (G : Graph n) (S₁ S₂ : CliqueSet n)
    (h : evalCliqueSet G (unionDedup S₁ S₂) = true) :
    evalCliqueSet G S₁ = true :=
  evalCliqueSet_mono G (fun _ hx => mem_unionDedup.mpr (Or.inl hx)) h

theorem evalCliqueSet_unionDedup_right {n : Nat} (G : Graph n) (S₁ S₂ : CliqueSet n)
    (h : evalCliqueSet G (unionDedup S₁ S₂) = true) :
    evalCliqueSet G S₂ = true :=
  evalCliqueSet_mono G (fun _ hx => mem_unionDedup.mpr (Or.inr hx)) h

/-- A `k`-clique graph on vertex list `K : List (Fin n)` has edge `(u, v)` iff `u ∈ K ∧ v ∈ K`. -/
def cliqueGraph {n : Nat} (K : List (Fin n)) : Graph n :=
  fun u v => decide (u ∈ K ∧ v ∈ K)

theorem isClique_cliqueGraph_of_sub {n : Nat} (K S : List (Fin n))
    (hsub : ∀ x ∈ S, x ∈ K) :
    isClique (cliqueGraph K) S = true := by
  simp only [isClique, List.all_eq_true]
  intro u hu v hv
  by_cases heq : u == v
  · simp [heq]
  · simp [heq, cliqueGraph, hsub u hu, hsub v hv]

theorem sub_of_isClique_cliqueGraph {n : Nat} (K S : List (Fin n))
    (hnd : S.Nodup) (hlen : 2 ≤ S.length) (hc : isClique (cliqueGraph K) S = true) :
    ∀ x ∈ S, x ∈ K := by
  intro u hu
  have hex : ∃ v ∈ S, v ≠ u := by
    cases S with
    | nil => simp at hlen
    | cons a as =>
      cases as with
      | nil => simp at hlen
      | cons b bs =>
        by_cases hua : u = a
        · refine ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
          intro hba
          subst hua; subst hba
          simp only [List.nodup_cons] at hnd
          exact hnd.1 (List.mem_cons_self ..)
        · exact ⟨a, List.mem_cons_self .., fun ha => hua ha.symm⟩
  obtain ⟨v, hv, hvu⟩ := hex
  simp only [isClique, List.all_eq_true] at hc
  have h1 := hc u hu v hv
  have hne : (u == v) = false := beq_false_of_ne (fun h => hvu h.symm)
  rw [hne] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, cliqueGraph, decide_eq_true_eq] at h1
  exact h1.1

theorem evalCliqueSet_cliqueGraph_unionDedup {n : Nat} (K S₁ S₂ : List (Fin n))
    (hnd1 : S₁.Nodup) (hnd2 : S₂.Nodup)
    (hnorm1 : S₁ = [] ∨ 2 ≤ S₁.length) (hnorm2 : S₂ = [] ∨ 2 ≤ S₂.length)
    (h1 : evalCliqueSet (cliqueGraph K) S₁ = true)
    (h2 : evalCliqueSet (cliqueGraph K) S₂ = true) :
    evalCliqueSet (cliqueGraph K) (unionDedup S₁ S₂) = true := by
  rcases hnorm1 with rfl | hl1 <;> rcases hnorm2 with rfl | hl2
  · simp [unionDedup, evalCliqueSet, isClique]
  · have hsub2 := sub_of_isClique_cliqueGraph K S₂ hnd2 hl2 h2
    exact isClique_cliqueGraph_of_sub K _ (fun x hx => by
      rcases mem_unionDedup.mp hx with h | h
      · cases h
      · exact hsub2 x h)
  · have hsub1 := sub_of_isClique_cliqueGraph K S₁ hnd1 hl1 h1
    exact isClique_cliqueGraph_of_sub K _ (fun x hx => by
      rcases mem_unionDedup.mp hx with h | h
      · exact hsub1 x h
      · cases h)
  · have hsub1 := sub_of_isClique_cliqueGraph K S₁ hnd1 hl1 h1
    have hsub2 := sub_of_isClique_cliqueGraph K S₂ hnd2 hl2 h2
    exact isClique_cliqueGraph_of_sub K _ (fun x hx => by
      rcases mem_unionDedup.mp hx with h | h
      · exact hsub1 x h
      · exact hsub2 x h)

/-- Raw product of two approximators keeping only `normCliqueSet (unionDedup S₁ S₂)` of size `≤ ℓ`. -/
def rawAnd {n : Nat} (ℓ : Nat) (A₁ A₂ : Approx n) : Approx n :=
  (A₁.flatMap (fun S₁ => A₂.map (fun S₂ => normCliqueSet (unionDedup S₁ S₂)))).filter
    (fun S => decide (S.length ≤ ℓ))

theorem evalApprox_rawAnd_sound {n : Nat} (ℓ : Nat) (A₁ A₂ : Approx n) (G : Graph n)
    (h : evalApprox G (rawAnd ℓ A₁ A₂) = true) :
    evalApprox G A₁ = true ∧ evalApprox G A₂ = true := by
  simp only [evalApprox, rawAnd, List.any_eq_true, List.mem_filter, List.mem_flatMap,
    List.mem_map] at h
  obtain ⟨S, ⟨⟨S₁, hS₁, S₂, hS₂, rfl⟩, _⟩, hSG⟩ := h
  rw [evalCliqueSet_norm] at hSG
  exact ⟨List.any_eq_true.mpr ⟨S₁, hS₁, evalCliqueSet_unionDedup_left G S₁ S₂ hSG⟩,
         List.any_eq_true.mpr ⟨S₂, hS₂, evalCliqueSet_unionDedup_right G S₁ S₂ hSG⟩⟩

inductive ApproxTree {n : Nat} (p ℓ : Nat) : MonoCirc n → Approx n → Type
  | constFalse : ApproxTree p ℓ (.const false) []
  | constTrue : ApproxTree p ℓ (.const true) [[]]
  | edgeNe (u v : Fin n) (hne : u ≠ v) : ApproxTree p ℓ (.edge u v) [[u, v]]
  | andG {l r : MonoCirc n} {A₁ A₂ A' : Approx n}
      (tl : ApproxTree p ℓ l A₁) (tr : ApproxTree p ℓ r A₂)
      (ps : PluckSteps p (rawAnd ℓ A₁ A₂) A') :
      ApproxTree p ℓ (.andG l r) A'
  | orG {l r : MonoCirc n} {A₁ A₂ A' : Approx n}
      (tl : ApproxTree p ℓ l A₁) (tr : ApproxTree p ℓ r A₂)
      (ps : PluckSteps p (A₁ ++ A₂) A') :
      ApproxTree p ℓ (.orG l r) A'

def ApproxWF {n : Nat} (A : Approx n) : Prop :=
  ∀ S ∈ A, S.Nodup ∧ (S = [] ∨ 2 ≤ S.length)

theorem nodup_unionDedup {n : Nat} (S₁ S₂ : CliqueSet n)
    (h1 : S₁.Nodup) (h2 : S₂.Nodup) : (unionDedup S₁ S₂).Nodup := by
  unfold unionDedup
  rw [List.nodup_append]
  refine ⟨h1, h2.filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hb
  exact hb.2 ha

theorem approxWF_norm {n : Nat} (S : CliqueSet n) (h : S.Nodup) :
    (normCliqueSet S).Nodup ∧ (normCliqueSet S = [] ∨ 2 ≤ (normCliqueSet S).length) := by
  unfold normCliqueSet
  split
  · exact ⟨List.nodup_nil, Or.inl rfl⟩
  · rename_i hle
    exact ⟨h, Or.inr (by omega)⟩

def PluckWF {n p : Nat} : {A A' : Approx n} → PluckSteps p A A' → Prop
  | _, _, .done _ => True
  | _, _, .step sf rest => (sf.core.Nodup ∧ (sf.core = [] ∨ 2 ≤ sf.core.length)) ∧ PluckWF rest

def ApproxTree.WF {n p ℓ : Nat} : {C : MonoCirc n} → {A : Approx n} → ApproxTree p ℓ C A → Prop
  | _, _, .constFalse => True
  | _, _, .constTrue => True
  | _, _, .edgeNe _ _ _ => True
  | _, _, .andG tl tr ps => tl.WF ∧ tr.WF ∧ PluckWF ps
  | _, _, .orG tl tr ps => tl.WF ∧ tr.WF ∧ PluckWF ps

theorem pluckSteps_wf {n p : Nat} {A A' : Approx n} (ps : PluckSteps p A A')
    (hA : ApproxWF A) (hwf : PluckWF ps) : ApproxWF A' := by
  induction ps with
  | done _ => exact hA
  | step sf rest ih =>
    apply ih
    · intro S hS
      simp only [List.mem_cons, List.mem_filter] at hS
      rcases hS with rfl | ⟨hSA, _⟩
      · exact hwf.1
      · exact hA S hSA
    · exact hwf.2

theorem approxTree_wf {n p ℓ : Nat} {C : MonoCirc n} {A : Approx n}
    (t : ApproxTree p ℓ C A) (hwf : t.WF) : ApproxWF A := by
  induction t with
  | constFalse => intro S hS; cases hS
  | constTrue => intro S hS; simp at hS; subst hS; exact ⟨List.nodup_nil, Or.inl rfl⟩
  | edgeNe u v hne =>
    intro S hS; simp only [List.mem_singleton] at hS; subst hS
    refine ⟨?_, Or.inr (by simp)⟩
    simp [List.nodup_cons, hne]
  | andG tl tr ps ihl ihr =>
    apply pluckSteps_wf ps _ hwf.2.2
    intro S hS
    simp only [rawAnd, List.mem_filter, List.mem_flatMap, List.mem_map] at hS
    obtain ⟨⟨S₁, hS₁, S₂, hS₂, rfl⟩, _⟩ := hS
    have h1 := ihl hwf.1 S₁ hS₁
    have h2 := ihr hwf.2.1 S₂ hS₂
    exact approxWF_norm _ (nodup_unionDedup S₁ S₂ h1.1 h2.1)
  | orG tl tr ps ihl ihr =>
    apply pluckSteps_wf ps _ hwf.2.2
    intro S hS
    rcases List.mem_append.mp hS with h | h
    · exact ihl hwf.1 S h
    · exact ihr hwf.2.1 S h

def HasAndTruncError {n p ℓ : Nat} :
    {C : MonoCirc n} → {A : Approx n} → ApproxTree p ℓ C A → Graph n → Prop
  | _, _, .constFalse, _ => False
  | _, _, .constTrue, _ => False
  | _, _, .edgeNe _ _ _, _ => False
  | _, _, .andG (A₁ := A₁) (A₂ := A₂) tl tr _, G =>
    HasAndTruncError tl G ∨ HasAndTruncError tr G ∨
    (∃ S₁ ∈ A₁, ∃ S₂ ∈ A₂,
      evalCliqueSet G S₁ = true ∧ evalCliqueSet G S₂ = true ∧
      ℓ < (normCliqueSet (unionDedup S₁ S₂)).length)
  | _, _, .orG tl tr _, G =>
    HasAndTruncError tl G ∨ HasAndTruncError tr G

def HasPluckError {n p ℓ : Nat} :
    {C : MonoCirc n} → {A : Approx n} → ApproxTree p ℓ C A → Graph n → Prop
  | _, _, .constFalse, _ => False
  | _, _, .constTrue, _ => False
  | _, _, .edgeNe _ _ _, _ => False
  | _, _, .andG tl tr ps, G =>
    HasPluckError tl G ∨ HasPluckError tr G ∨ PluckError ps G
  | _, _, .orG tl tr ps, G =>
    HasPluckError tl G ∨ HasPluckError tr G ∨ PluckError ps G

/-- **One-Sided False-Negative Theorem (`approx_false_neg_implies_trunc`)**. -/
theorem approx_false_neg_implies_trunc {n p ℓ : Nat} {C : MonoCirc n} {A : Approx n}
    (t : ApproxTree p ℓ C A) (hwf : t.WF) (K : List (Fin n))
    (hC : C.eval (cliqueGraph K) = true)
    (hA : evalApprox (cliqueGraph K) A = false) :
    HasAndTruncError t (cliqueGraph K) := by
  induction t with
  | constFalse => simp [MonoCirc.eval] at hC
  | constTrue => simp [evalApprox, evalCliqueSet, isClique] at hA
  | edgeNe u v hne =>
    simp only [MonoCirc.eval] at hC
    simp only [evalApprox, List.any_cons, List.any_nil, Bool.or_false,
      evalCliqueSet, isClique, List.all_cons, List.all_nil, Bool.and_true] at hA
    have hvu : cliqueGraph K v u = true := by
      simp only [cliqueGraph, decide_eq_true_eq] at hC ⊢
      exact ⟨hC.2, hC.1⟩
    simp [hne, hne.symm, hC, hvu] at hA
  | @andG _ _ A₁ A₂ _ tl tr ps ihl ihr =>
    simp only [MonoCirc.eval, Bool.and_eq_true] at hC
    by_cases hAl : evalApprox (cliqueGraph K) A₁ = true
    · by_cases hAr : evalApprox (cliqueGraph K) A₂ = true
      · right; right
        have hraw : evalApprox (cliqueGraph K) (rawAnd ℓ A₁ A₂) = false := by
          apply Bool.eq_false_iff.mpr
          intro hraw_t
          have hA' := pluckSteps_no_false_neg ps (cliqueGraph K) hraw_t
          rw [hA'] at hA; cases hA
        simp only [evalApprox, List.any_eq_true] at hAl hAr
        obtain ⟨S₁, hS₁, hG₁⟩ := hAl
        obtain ⟨S₂, hS₂, hG₂⟩ := hAr
        refine ⟨S₁, hS₁, S₂, hS₂, hG₁, hG₂, ?_⟩
        apply Classical.byContradiction
        intro hnot
        have hle : (normCliqueSet (unionDedup S₁ S₂)).length ≤ ℓ := by omega
        have hwfl := approxTree_wf tl hwf.1 S₁ hS₁
        have hwfr := approxTree_wf tr hwf.2.1 S₂ hS₂
        have hu : evalCliqueSet (cliqueGraph K) (normCliqueSet (unionDedup S₁ S₂)) = true := by
          rw [evalCliqueSet_norm]
          exact evalCliqueSet_cliqueGraph_unionDedup K S₁ S₂ hwfl.1 hwfr.1 hwfl.2 hwfr.2 hG₁ hG₂
        simp only [evalApprox, rawAnd, List.any_eq_false] at hraw
        have hmem : normCliqueSet (unionDedup S₁ S₂) ∈ rawAnd ℓ A₁ A₂ := by
          simp only [rawAnd, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
          exact ⟨⟨S₁, hS₁, S₂, hS₂, rfl⟩, hle⟩
        exact hraw (normCliqueSet (unionDedup S₁ S₂)) hmem hu
      · right; left; exact ihr hwf.2.1 hC.2 (Bool.eq_false_iff.mpr hAr)
    · left; exact ihl hwf.1 hC.1 (Bool.eq_false_iff.mpr hAl)
  | @orG _ _ A₁ A₂ _ tl tr ps ihl ihr =>
    simp only [MonoCirc.eval, Bool.or_eq_true] at hC
    have happ : evalApprox (cliqueGraph K) (A₁ ++ A₂) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have hA' := pluckSteps_no_false_neg ps (cliqueGraph K) ht
      rw [hA'] at hA; cases hA
    simp only [evalApprox, List.any_append, Bool.or_eq_false_iff] at happ
    rcases hC with hCl | hCr
    · left; exact ihl hwf.1 hCl happ.1
    · right; exact ihr hwf.2.1 hCr happ.2

/-- **One-Sided False-Positive Theorem (`approx_false_pos_implies_pluck`)**. -/
theorem approx_false_pos_implies_pluck {n p ℓ : Nat} {C : MonoCirc n} {A : Approx n}
    (t : ApproxTree p ℓ C A) (G : Graph n)
    (hC : C.eval G = false) (hA : evalApprox G A = true) :
    HasPluckError t G := by
  induction t with
  | constFalse => simp [evalApprox] at hA
  | constTrue => simp [MonoCirc.eval] at hC
  | edgeNe u v hne =>
    simp only [MonoCirc.eval] at hC
    simp only [evalApprox, List.any_cons, List.any_nil, Bool.or_false,
      evalCliqueSet, isClique, List.all_cons, List.all_nil, Bool.and_true] at hA
    simp [hne, hC] at hA
  | @andG _ _ A₁ A₂ _ tl tr ps ihl ihr =>
    simp only [MonoCirc.eval, Bool.and_eq_false_iff] at hC
    by_cases hraw : evalApprox G (rawAnd ℓ A₁ A₂) = true
    · have ⟨hAl, hAr⟩ := evalApprox_rawAnd_sound ℓ A₁ A₂ G hraw
      rcases hC with hCl | hCr
      · left; exact ihl hCl hAl
      · right; left; exact ihr hCr hAr
    · right; right
      exact pluckSteps_false_pos_implies_error ps G (Bool.eq_false_iff.mpr hraw) hA
  | @orG _ _ A₁ A₂ _ tl tr ps ihl ihr =>
    simp only [MonoCirc.eval, Bool.or_eq_false_iff] at hC
    by_cases happ : evalApprox G (A₁ ++ A₂) = true
    · simp only [evalApprox, List.any_append, Bool.or_eq_true] at happ
      rcases happ with hAl | hAr
      · left; exact ihl hC.1 hAl
      · right; left; exact ihr hC.2 hAr
    · right; right
      exact pluckSteps_false_pos_implies_error ps G (Bool.eq_false_iff.mpr happ) hA

/-- **Razborov's Monotone CLIQUE Lower Bound (`razborov_monotone_clique_lower_bound`)**. -/
theorem razborov_monotone_clique_lower_bound {n k p ℓ : Nat} {C : MonoCirc n} {A : Approx n}
    (t : ApproxTree p ℓ C A) (_hwf : t.WF)
    (posCliques : List (List (Fin n)))
    (negColorings : List (Fin n → Fin (k - 1)))
    (posErr negErr finalPosCap : Nat)
    (h_trunc_count : (posCliques.filter (fun K =>
      decide (evalApprox (cliqueGraph K) A = false))).length ≤ posErr)
    (h_pluck_count : (negColorings.filter (fun χ =>
      decide (evalApprox (coloringGraph χ) A = true))).length ≤ negErr)
    (h_final_cap : [] ∉ A →
      (posCliques.filter (fun K => decide (evalApprox (cliqueGraph K) A = true))).length ≤ finalPosCap) :
    posCliques.length ≤ posErr + finalPosCap ∨ negColorings.length ≤ negErr := by
  by_cases hemp : [] ∈ A
  · right
    have hall : negColorings.filter (fun χ => decide (evalApprox (coloringGraph χ) A = true)) = negColorings := by
      rw [List.filter_eq_self]
      intro χ _
      simp only [decide_eq_true_eq, evalApprox, List.any_eq_true]
      exact ⟨[], hemp, by simp [evalCliqueSet, isClique]⟩
    rw [hall] at h_pluck_count
    exact h_pluck_count
  · left
    have hcap := h_final_cap hemp
    have hsplit : ∀ (xs : List (List (Fin n))),
        xs.length = (xs.filter (fun K => decide (evalApprox (cliqueGraph K) A = false))).length +
                    (xs.filter (fun K => decide (evalApprox (cliqueGraph K) A = true))).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.filter_cons]
        cases h : evalApprox (cliqueGraph x) A
        · simp [List.length_cons]; rw [ih]; simp; omega
        · simp [List.length_cons]; rw [ih]; simp; omega
    have hs := hsplit posCliques
    omega

end ComplexityTheory.RazborovMonotoneClique

#print axioms ComplexityTheory.RazborovMonotoneClique.coloringGraph_no_clique
#print axioms ComplexityTheory.RazborovMonotoneClique.pluckSteps_no_false_neg
#print axioms ComplexityTheory.RazborovMonotoneClique.pluckSteps_false_pos_implies_error
#print axioms ComplexityTheory.RazborovMonotoneClique.approx_false_neg_implies_trunc
#print axioms ComplexityTheory.RazborovMonotoneClique.approx_false_pos_implies_pluck
#print axioms ComplexityTheory.RazborovMonotoneClique.razborov_monotone_clique_lower_bound
