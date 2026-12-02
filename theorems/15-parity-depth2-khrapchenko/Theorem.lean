/-!
# Lower Bounds for Parity in Restricted Models: Depth-2 Circuits & Khrapchenko's Formula Bound

Zero-dependency Lean 4 formalization of two classical lower bounds for the
Boolean parity function `PARITY_n : {0, 1}^n → {0, 1}`:

1. **Depth-2 (DNF / CNF) Exponential Lower Bound**:
   Every DNF formula (and dually every CNF formula) computing `PARITY_n` for
   `n ≥ 1` requires at least `2^(n - 1)` terms (resp. clauses).

2. **Khrapchenko's Formula Size Lower Bound (1971)**:
   For every De Morgan formula `F` separating `A ⊆ F⁻¹(1)` from `B ⊆ F⁻¹(0)`,
   `|E(A, B)|² ≤ L(F) · |A| · |B|`, where `L(F)` is the leaf count of `F` and
   `E(A, B)` is the set of Hamming-distance-1 edges between `A` and `B`.
   Instantiating on `PARITY_n` yields `L(F) ≥ n²` for every De Morgan formula
   computing `PARITY_n` (`n ≥ 1`).
-/

namespace ComplexityTheory.ParityLowerBounds

/-! ## 1. Boolean Inputs, Bit Flips, and Parity -/

/-- Flip the `i`-th bit of an `n`-bit input. -/
def flip {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !(x j) else x j

theorem flip_self {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    flip x i i = !(x i) := by
  simp [flip]

theorem flip_ne {n : Nat} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flip x i j = x j := by
  simp [flip, h]

theorem flip_involutive {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

theorem flip_injective {n : Nat} (x : Fin n → Bool) {i j : Fin n}
    (h : flip x i = flip x j) : i = j := by
  by_cases hij : i = j
  · exact hij
  · have := congrFun h i
    simp [flip, hij] at this

/-- Recursive definition of `PARITY_n`. -/
def parity : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, x => xor (x 0) (parity (fun i => x i.succ))

private theorem xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

private theorem xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

/-- Flipping any single coordinate negates `PARITY_n`. -/
theorem parity_flip : {n : Nat} → (x : Fin n → Bool) → (i : Fin n) →
    parity (flip x i) = !(parity x)
  | 0, _, i => Fin.elim0 i
  | n + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · have htail : (fun j : Fin n => flip x 0 j.succ) = (fun j : Fin n => x j.succ) := by
        funext j; exact flip_ne x (Fin.succ_ne_zero j)
      rw [parity, parity, flip_self, htail, xor_not_left]
    · intro i'
      have h0 : flip x i'.succ 0 = x 0 := flip_ne x (Fin.succ_ne_zero i').symm
      have htail : (fun j : Fin n => flip x i'.succ j.succ) =
          flip (fun j : Fin n => x j.succ) i' := by
        funext j
        by_cases h : j = i'
        · subst h; simp [flip]
        · have h' : j.succ ≠ i'.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp [flip, h, h']
      rw [parity, parity, h0, htail, parity_flip (fun j => x j.succ) i', xor_not_right]

/-! ## 2. Complete Enumeration of `{0, 1}^n` -/

/-- Cons a Boolean head onto an `n`-bit input. -/
def consInput {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cases b x

theorem consInput_zero {n : Nat} (b : Bool) (x : Fin n → Bool) :
    consInput b x 0 = b := rfl

theorem consInput_succ {n : Nat} (b : Bool) (x : Fin n → Bool) (i : Fin n) :
    consInput b x i.succ = x i := rfl

theorem consInput_inj {n : Nat} {b₁ b₂ : Bool} {x₁ x₂ : Fin n → Bool}
    (h : consInput b₁ x₁ = consInput b₂ x₂) : b₁ = b₂ ∧ x₁ = x₂ := by
  constructor
  · exact congrFun h 0
  · funext i; exact congrFun h i.succ

/-- Complete duplicate-free enumeration of all `2^n` inputs in `{0, 1}^n`. -/
def allInputs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (allInputs n).map (consInput false) ++ (allInputs n).map (consInput true)

theorem allInputs_length : ∀ n, (allInputs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp [allInputs, allInputs_length n, Nat.pow_succ, Nat.mul_two]

theorem mem_allInputs : ∀ {n} (x : Fin n → Bool), x ∈ allInputs n
  | 0, x => by
    simp only [allInputs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | n + 1, x => by
    have hx : x = consInput (x 0) (fun i => x i.succ) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hx]
    simp only [allInputs, List.mem_append, List.mem_map]
    cases x 0
    · left; exact ⟨fun i => x i.succ, mem_allInputs _, rfl⟩
    · right; exact ⟨fun i => x i.succ, mem_allInputs _, rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a', ha', heq⟩
    exact hl.1 (hf a' a heq ▸ ha')

theorem allInputs_nodup : ∀ n, (allInputs n).Nodup
  | 0 => by simp [allInputs]
  | n + 1 => by
    rw [allInputs, List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => (consInput_inj h).2) (allInputs_nodup n),
            nodup_map_inj (fun _ _ h => (consInput_inj h).2) (allInputs_nodup n), ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨x', _, rfl⟩
    rcases List.mem_map.mp hy with ⟨y', _, rfl⟩
    have hb := (consInput_inj heq).1
    cases hb

theorem parity_cons {n : Nat} (b : Bool) (x : Fin n → Bool) :
    parity (consInput b x) = xor b (parity x) := rfl

private theorem filter_length_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun a => p (f a))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

private theorem filter_length_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a => !(p a))).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- For `n ≥ 1`, `PARITY_n` accepts exactly `2^(n - 1)` inputs. -/
private theorem nodup_filter {α : Type} {l : List α} (p : α → Bool) (hl : l.Nodup) :
    (l.filter p).Nodup :=
  hl.filter p

theorem parity_true_count : ∀ {n : Nat}, n ≥ 1 →
    ((allInputs n).filter (fun x => parity x)).length = 2 ^ (n - 1)
  | 0, h => absurd h (by omega)
  | 1, _ => by
    rfl
  | n + 2, _ => by
    change (((allInputs (n + 1)).map (consInput false) ++
      (allInputs (n + 1)).map (consInput true)).filter parity).length = 2 ^ (n + 1)
    rw [List.filter_append, List.length_append, filter_length_map, filter_length_map]
    have h1 : (fun x : Fin (n + 1) → Bool => parity (consInput false x)) = parity := by
      funext x; simp [parity_cons]
    have h2 : (fun x : Fin (n + 1) → Bool => parity (consInput true x)) =
        (fun x => !(parity x)) := by
      funext x; simp [parity_cons]
    rw [h1, h2, filter_length_add_not, allInputs_length]

/-- For `n ≥ 1`, `PARITY_n` rejects exactly `2^(n - 1)` inputs. -/
theorem parity_false_count {n : Nat} (hn : n ≥ 1) :
    ((allInputs n).filter (fun x => !(parity x))).length = 2 ^ (n - 1) := by
  have hsum := filter_length_add_not (allInputs n) parity
  rw [parity_true_count hn, allInputs_length] at hsum
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_two]
  omega

/-! ## 3. Depth-2 (DNF and CNF) Exponential Lower Bound for Parity -/

/-- A Boolean literal over `Fin n`. -/
structure Literal (n : Nat) where
  var : Fin n
  neg : Bool
  deriving DecidableEq

def Literal.eval {n : Nat} (l : Literal n) (x : Fin n → Bool) : Bool :=
  if l.neg then !(x l.var) else x l.var

/-- A conjunctive term (AND of literals). -/
abbrev Term (n : Nat) := List (Literal n)

def Term.eval {n : Nat} (t : Term n) (x : Fin n → Bool) : Bool :=
  t.all (fun l => l.eval x)

def Term.mentions {n : Nat} (t : Term n) (i : Fin n) : Prop :=
  ∃ l ∈ t, l.var = i

/-- A DNF formula (OR of conjunctive terms). -/
abbrev DNF (n : Nat) := List (Term n)

def DNF.eval {n : Nat} (d : DNF n) (x : Fin n → Bool) : Bool :=
  d.any (fun t => t.eval x)

/-- If a term does not mention variable `i`, flipping `i` leaves its value unchanged. -/
theorem Term.eval_flip_of_not_mentions {n : Nat} {t : Term n} {i : Fin n}
    (hnot : ¬ t.mentions i) (x : Fin n → Bool) :
    t.eval (flip x i) = t.eval x := by
  simp only [Term.eval]
  induction t with
  | nil => rfl
  | cons l rest ih =>
    have hli : l.var ≠ i := fun heq => hnot ⟨l, List.mem_cons_self .., heq⟩
    have hrest : ¬ Term.mentions rest i := fun ⟨l', hl', hv⟩ =>
      hnot ⟨l', List.mem_cons_of_mem l hl', hv⟩
    rw [List.all_cons, List.all_cons, ih hrest]
    simp only [Literal.eval, flip_ne x hli]

/-- Every satisfiable term in a DNF computing `PARITY_n` must mention all `n` variables. -/
theorem dnf_term_mentions_all {n : Nat} {d : DNF n}
    (hcomp : ∀ x, d.eval x = parity x)
    {t : Term n} (ht : t ∈ d) {x : Fin n → Bool} (hx : t.eval x = true) :
    ∀ i : Fin n, t.mentions i := by
  intro i
  apply Classical.byContradiction
  intro hnot
  have htx : d.eval x = true := List.any_eq_true.mpr ⟨t, ht, hx⟩
  have htflip : t.eval (flip x i) = true := by
    rw [Term.eval_flip_of_not_mentions hnot x]; exact hx
  have hdflip : d.eval (flip x i) = true := List.any_eq_true.mpr ⟨t, ht, htflip⟩
  rw [hcomp x] at htx
  rw [hcomp (flip x i), parity_flip x i, htx] at hdflip
  cases hdflip

/-- A term mentioning every variable is satisfied by at most one input. -/
theorem full_term_unique_input {n : Nat} {t : Term n}
    (hfull : ∀ i : Fin n, t.mentions i)
    {x y : Fin n → Bool} (hx : t.eval x = true) (hy : t.eval y = true) :
    x = y := by
  funext i
  rcases hfull i with ⟨l, hl, hvar⟩
  have hlx : l.eval x = true := List.all_eq_true.mp hx l hl
  have hly : l.eval y = true := List.all_eq_true.mp hy l hl
  rw [← hvar]
  simp only [Literal.eval] at hlx hly
  cases hneg : l.neg <;> simp [hneg] at hlx hly <;> simp [hlx, hly]

private theorem nodup_le_length_of_inj {α β : Type}
    (A : List α) (B : List β) (f : α → β)
    (hA : A.Nodup)
    (hmem : ∀ a ∈ A, f a ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ = f a₂ → a₁ = a₂) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hA
    have haB : f a ∈ B := hmem a (List.mem_cons_self ..)
    have ⟨B₁, B₂, hB⟩ := List.append_of_mem haB
    have hrest : rest.length ≤ (B₁ ++ B₂).length := by
      apply ih (B₁ ++ B₂) hA.2
      · intro a' ha'
        have hmem' : f a' ∈ B := hmem a' (List.mem_cons_of_mem a ha')
        rw [hB] at hmem'
        simp only [List.mem_append, List.mem_cons] at hmem' ⊢
        rcases hmem' with h1 | hEq | h2
        · exact Or.inl h1
        · exact absurd (hinj a' (List.mem_cons_of_mem a ha') a (List.mem_cons_self ..) hEq)
            (fun heq => hA.1 (heq ▸ ha'))
        · exact Or.inr h2
      · intro a₁ h1 a₂ h2 heq
        exact hinj a₁ (List.mem_cons_of_mem a h1) a₂ (List.mem_cons_of_mem a h2) heq
    rw [hB]
    simp only [List.length_append, List.length_cons] at hrest ⊢
    omega

/-- **Depth-2 DNF Lower Bound for Parity**:
    Any DNF computing `PARITY_n` (`n ≥ 1`) has at least `2^(n - 1)` terms. -/
theorem parity_dnf_size_lower_bound {n : Nat} (hn : n ≥ 1) (d : DNF n)
    (hcomp : ∀ x, d.eval x = parity x) :
    2 ^ (n - 1) ≤ d.length := by
  let A := (allInputs n).filter (fun x => parity x)
  have hAnodup : A.Nodup := nodup_filter _ (allInputs_nodup n)
  have hAlen : A.length = 2 ^ (n - 1) := parity_true_count hn
  rw [← hAlen]
  -- Map each accepting input `x ∈ A` to a witnessing term `t ∈ d`
  have hwit : ∀ x : Fin n → Bool, x ∈ A → ∃ t ∈ d, t.eval x = true := by
    intro x hx
    have hp : parity x = true := (List.mem_filter.mp hx).2
    have hd : d.eval x = true := by rw [hcomp x]; exact hp
    exact List.any_eq_true.mp hd
  classical
  let pickTerm : (Fin n → Bool) → Term n := fun x =>
    if h : x ∈ A then Classical.choose (hwit x h) else []
  apply nodup_le_length_of_inj A d pickTerm hAnodup
  · intro x hx
    simp only [pickTerm, hx, ↓reduceDIte]
    exact (Classical.choose_spec (hwit x hx)).1
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [pickTerm, hx₁, hx₂, ↓reduceDIte] at heq
    have hspec₁ := Classical.choose_spec (hwit x₁ hx₁)
    have hspec₂ := Classical.choose_spec (hwit x₂ hx₂)
    rw [← heq] at hspec₂
    have hfull := dnf_term_mentions_all hcomp hspec₁.1 hspec₁.2
    exact full_term_unique_input hfull hspec₁.2 hspec₂.2

/-- A disjunctive clause (OR of literals). -/
abbrev Clause (n : Nat) := List (Literal n)

def Clause.eval {n : Nat} (c : Clause n) (x : Fin n → Bool) : Bool :=
  c.any (fun l => l.eval x)

/-- A CNF formula (AND of disjunctive clauses). -/
abbrev CNF (n : Nat) := List (Clause n)

def CNF.eval {n : Nat} (φ : CNF n) (x : Fin n → Bool) : Bool :=
  φ.all (fun c => c.eval x)

private def Literal.flipNeg {n : Nat} (l : Literal n) : Literal n :=
  { var := l.var, neg := !l.neg }

private theorem Literal.eval_flipNeg {n : Nat} (l : Literal n) (x : Fin n → Bool) :
    l.flipNeg.eval x = !(l.eval x) := by
  cases h : l.neg <;> simp [Literal.eval, Literal.flipNeg, h]

private theorem clause_eval_neg_eq_term {n : Nat} (c : Clause n) (x : Fin n → Bool) :
    (!(Clause.eval c x)) = Term.eval (c.map Literal.flipNeg) x := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    simp only [Clause.eval, Term.eval, List.any_cons, List.map_cons, List.all_cons,
      Bool.not_or, Literal.eval_flipNeg] at ih ⊢
    rw [ih]

private theorem cnf_neg_eq_dnf {n : Nat} (φ : CNF n) (x : Fin n → Bool) :
    DNF.eval (φ.map (fun c => c.map Literal.flipNeg)) x = (!(CNF.eval φ x)) := by
  induction φ with
  | nil => rfl
  | cons c rest ih =>
    simp only [DNF.eval, CNF.eval, List.map_cons, List.any_cons, List.all_cons,
      Bool.not_and] at ih ⊢
    rw [← clause_eval_neg_eq_term, ih]

private theorem term_flip_var {n : Nat} (i0 : Fin n) (t : Term n) (x : Fin n → Bool) :
    Term.eval (t.map (fun l => if l.var = i0 then l.flipNeg else l)) x =
    Term.eval t (flip x i0) := by
  induction t with
  | nil => rfl
  | cons l rest ih =>
    simp only [Term.eval, List.map_cons, List.all_cons] at ih ⊢
    rw [ih]
    congr 1
    by_cases h : l.var = i0
    · simp only [h, ↓reduceIte, Literal.eval_flipNeg]
      cases hneg : l.neg <;> simp [Literal.eval, flip, h, hneg]
    · simp only [h, ↓reduceIte, Literal.eval, flip]

private theorem dnf_flip_var {n : Nat} (i0 : Fin n) (d : DNF n) (x : Fin n → Bool) :
    DNF.eval (d.map (fun t => t.map (fun l => if l.var = i0 then l.flipNeg else l))) x =
    DNF.eval d (flip x i0) := by
  induction d with
  | nil => rfl
  | cons t rest ih =>
    simp only [DNF.eval, List.map_cons, List.any_cons] at ih ⊢
    rw [term_flip_var, ih]

/-- **Depth-2 CNF Lower Bound for Parity**:
    Any CNF computing `PARITY_n` (`n ≥ 1`) has at least `2^(n - 1)` clauses. -/
theorem parity_cnf_size_lower_bound {n : Nat} (hn : n ≥ 1) (φ : CNF n)
    (hcomp : ∀ x, φ.eval x = parity x) :
    2 ^ (n - 1) ≤ φ.length := by
  let d : DNF n := φ.map (fun c => c.map Literal.flipNeg)
  let i0 : Fin n := ⟨0, hn⟩
  let d' : DNF n := d.map (fun t => t.map (fun l =>
    if l.var = i0 then l.flipNeg else l))
  have hd'_comp : ∀ x, d'.eval x = parity x := by
    intro x
    rw [dnf_flip_var, cnf_neg_eq_dnf, hcomp (flip x i0), parity_flip x i0, Bool.not_not]
  have hlb := parity_dnf_size_lower_bound hn d' hd'_comp
  simpa [d', d] using hlb

/-! ## 4. Khrapchenko's Formula Size Lower Bound (1971) -/

/-- De Morgan Boolean formulas over `n` variables (fan-in 2 AND/OR with negated leaves). -/
inductive DMFormula (n : Nat) : Type where
  | pos : Fin n → DMFormula n
  | neg : Fin n → DMFormula n
  | and : DMFormula n → DMFormula n → DMFormula n
  | or  : DMFormula n → DMFormula n → DMFormula n

/-- Formula size measured by leaf count `L(F)`. -/
def DMFormula.leafSize {n : Nat} : DMFormula n → Nat
  | .pos _ => 1
  | .neg _ => 1
  | .and f g => f.leafSize + g.leafSize
  | .or f g => f.leafSize + g.leafSize

/-- Semantics of a De Morgan formula. -/
def DMFormula.eval {n : Nat} : DMFormula n → (Fin n → Bool) → Bool
  | .pos i, x => x i
  | .neg i, x => !(x i)
  | .and f g, x => f.eval x && g.eval x
  | .or f g, x => f.eval x || g.eval x

/-- Two inputs differ at exactly one coordinate (Hamming distance 1). -/
def diffOne {n : Nat} (x y : Fin n → Bool) : Prop :=
  ∃ i : Fin n, y = flip x i

theorem diffOne_symm {n : Nat} {x y : Fin n → Bool} (h : diffOne x y) :
    diffOne y x := by
  rcases h with ⟨i, rfl⟩
  exact ⟨i, (flip_involutive x i).symm⟩

noncomputable def diffOneB {n : Nat} (x y : Fin n → Bool) : Bool :=
  @decide (diffOne x y) (Classical.propDecidable _)

theorem diffOneB_eq_true {n : Nat} {x y : Fin n → Bool} :
    diffOneB x y = true ↔ diffOne x y := by
  simp [diffOneB]

theorem diffOneB_symm {n : Nat} (x y : Fin n → Bool) :
    diffOneB x y = diffOneB y x := by
  cases h : diffOneB x y
  · cases h' : diffOneB y x
    · rfl
    · exact absurd (diffOne_symm (diffOneB_eq_true.mp h')) (by
        intro hxy; rw [diffOneB_eq_true.mpr hxy] at h; cases h)
  · exact (diffOneB_eq_true.mpr (diffOne_symm (diffOneB_eq_true.mp h))).symm

/-- Number of Hamming-distance-1 edges between finite sets `A` and `B`. -/
noncomputable def edgeCount {n : Nat} (A B : List (Fin n → Bool)) : Nat :=
  (A.map (fun x => (B.filter (fun y => diffOneB x y)).length)).sum

private theorem sum_map_filter_add {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum + ((l.filter (fun a => !(p a))).map f).sum =
    (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp <;> omega

theorem edgeCount_filter_left {n : Nat} (A B : List (Fin n → Bool))
    (p : (Fin n → Bool) → Bool) :
    edgeCount (A.filter p) B + edgeCount (A.filter (fun x => !(p x))) B =
    edgeCount A B :=
  sum_map_filter_add A p _

private theorem edgeCount_cons_right {n : Nat} (B : List (Fin n → Bool))
    (x : Fin n → Bool) (rest : List (Fin n → Bool)) :
    edgeCount B (x :: rest) = (B.filter (fun y => diffOneB y x)).length + edgeCount B rest := by
  induction B with
  | nil => simp [edgeCount]
  | cons y restB ih =>
    simp only [edgeCount, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    cases diffOneB y x <;> simp <;> omega

theorem edgeCount_comm {n : Nat} (A B : List (Fin n → Bool)) :
    edgeCount A B = edgeCount B A := by
  induction A with
  | nil =>
    simp only [edgeCount, List.map_nil, List.sum_nil]
    induction B with
    | nil => rfl
    | cons y rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_nil, List.length_nil, Nat.zero_add]
      exact ih
  | cons x rest ih =>
    rw [edgeCount_cons_right]
    simp only [edgeCount, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    have hfun : (fun y => diffOneB x y) = (fun y => diffOneB y x) := by
      funext y; exact diffOneB_symm x y
    rw [hfun]

private theorem filter_subsingleton_length {α : Type} {l : List α} (hl : l.Nodup)
    {p : α → Bool} (huniq : ∀ y₁ ∈ l, ∀ y₂ ∈ l, p y₁ = true → p y₂ = true → y₁ = y₂) :
    (l.filter p).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons y rest ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filter_cons]
    cases hp : p y
    · exact ih hl.2 (fun y₁ h1 y₂ h2 =>
        huniq y₁ (List.mem_cons_of_mem y h1) y₂ (List.mem_cons_of_mem y h2))
    · have hzero : rest.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y' hy' hp'
        have heq := huniq y' (List.mem_cons_of_mem y hy') y (List.mem_cons_self ..) hp' hp
        exact hl.1 (heq ▸ hy')
      simp [hzero]

private theorem sum_map_le_length {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ a ∈ l, f a ≤ 1) : (l.map f).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- Base case: if `A` and `B` disagree on coordinate `i`, then `|E(A, B)| ≤ |A|`. -/
private theorem edgeCount_le_left_of_sep {n : Nat} {A B : List (Fin n → Bool)}
    (hB : B.Nodup) (i : Fin n) (b : Bool)
    (hA : ∀ x ∈ A, x i = b) (hBsep : ∀ y ∈ B, y i = !b) :
    edgeCount A B ≤ A.length := by
  apply sum_map_le_length
  intro x hx
  apply filter_subsingleton_length hB
  intro y₁ hy₁ y₂ hy₂ hd₁ hd₂
  rcases diffOneB_eq_true.mp hd₁ with ⟨j₁, rfl⟩
  rcases diffOneB_eq_true.mp hd₂ with ⟨j₂, rfl⟩
  have hj₁ : j₁ = i := by
    apply Classical.byContradiction; intro hne
    have h1 := hBsep (flip x j₁) hy₁
    rw [flip_ne x (Ne.symm hne), hA x hx] at h1
    cases b <;> cases h1
  have hj₂ : j₂ = i := by
    apply Classical.byContradiction; intro hne
    have h2 := hBsep (flip x j₂) hy₂
    rw [flip_ne x (Ne.symm hne), hA x hx] at h2
    cases b <;> cases h2
  subst hj₁; subst hj₂; rfl

/-- Pure natural-number AM-GM inequality: `4 u v ≤ (u + v)²`. -/
private theorem four_mul_le_sq_add (u v : Nat) :
    4 * (u * v) ≤ (u + v) * (u + v) := by
  by_cases h : u ≤ v
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (u + (u + d)) * (u + (u + d)) = 4 * (u * (u + d)) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d u]
      omega
    omega
  · have h' : v ≤ u := Nat.le_of_not_le h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    have : (v + d + v) * (v + d + v) = 4 * ((v + d) * v) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d v]
      omega
    omega

private theorem le_of_sq_le_sq {x y : Nat} (h : x * x ≤ y * y) : x ≤ y := by
  apply Classical.byContradiction
  intro hgt
  have hlt : y < x := Nat.lt_of_not_le hgt
  have : y * y < x * x := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  omega

/-- Inductive algebraic step of Khrapchenko's theorem over `Nat` (no division or reals). -/
theorem khrapchenko_step {e1 e2 L1 L2 a1 a2 b : Nat}
    (h1 : e1 * e1 ≤ L1 * a1 * b) (h2 : e2 * e2 ≤ L2 * a2 * b) :
    (e1 + e2) * (e1 + e2) ≤ (L1 + L2) * (a1 + a2) * b := by
  have hcross_sq : (2 * (e1 * e2)) * (2 * (e1 * e2)) ≤
      ((L1 * a2 + L2 * a1) * b) * ((L1 * a2 + L2 * a1) * b) := by
    calc (2 * (e1 * e2)) * (2 * (e1 * e2))
        = 4 * ((e1 * e1) * (e2 * e2)) := by
          have : (2 * (e1 * e2)) * (2 * (e1 * e2)) = 4 * (e1 * e1 * (e2 * e2)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          exact this
      _ ≤ 4 * ((L1 * a1 * b) * (L2 * a2 * b)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul h1 h2)
      _ = 4 * ((L1 * a2 * b) * (L2 * a1 * b)) := by
          congr 1
          simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (L1 * a2 * b + L2 * a1 * b) * (L1 * a2 * b + L2 * a1 * b) :=
          four_mul_le_sq_add (L1 * a2 * b) (L2 * a1 * b)
      _ = ((L1 * a2 + L2 * a1) * b) * ((L1 * a2 + L2 * a1) * b) := by
          rw [← Nat.add_mul]
  have hcross : 2 * (e1 * e2) ≤ (L1 * a2 + L2 * a1) * b :=
    le_of_sq_le_sq hcross_sq
  have hexp1 : (e1 + e2) * (e1 + e2) = e1 * e1 + 2 * (e1 * e2) + e2 * e2 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm e2 e1]
    omega
  have hexp2 : (L1 + L2) * (a1 + a2) * b =
      L1 * a1 * b + (L1 * a2 + L2 * a1) * b + L2 * a2 * b := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  rw [hexp1, hexp2]
  omega

/-- **Khrapchenko's Formula Size Lower Bound (1971)**:
    For any De Morgan formula `F` and duplicate-free sets `A ⊆ F⁻¹(1)` and `B ⊆ F⁻¹(0)`,
    `|E(A, B)|² ≤ L(F) · |A| · |B|`. -/
theorem khrapchenko_bound {n : Nat} (F : DMFormula n) :
    ∀ {A B : List (Fin n → Bool)},
      A.Nodup → B.Nodup →
      (∀ x ∈ A, F.eval x = true) →
      (∀ y ∈ B, F.eval y = false) →
      edgeCount A B * edgeCount A B ≤ F.leafSize * A.length * B.length := by
  induction F with
  | pos i =>
    intro A B hAn hBn hA hB
    have h1 : edgeCount A B ≤ A.length :=
      edgeCount_le_left_of_sep hBn i true hA (fun y hy => by simpa [DMFormula.eval] using hB y hy)
    have h2 : edgeCount A B ≤ B.length := by
      rw [edgeCount_comm]
      exact edgeCount_le_left_of_sep hAn i false
        (fun y hy => by simpa [DMFormula.eval] using hB y hy)
        (fun x hx => by simpa [DMFormula.eval] using hA x hx)
    simp only [DMFormula.leafSize, Nat.one_mul]
    exact Nat.mul_le_mul h1 h2
  | neg i =>
    intro A B hAn hBn hA hB
    have hA' : ∀ x ∈ A, x i = false := fun x hx => by
      have := hA x hx; simp [DMFormula.eval] at this; exact this
    have hB' : ∀ y ∈ B, y i = true := fun y hy => by
      have := hB y hy; simp [DMFormula.eval] at this; exact this
    have h1 : edgeCount A B ≤ A.length :=
      edgeCount_le_left_of_sep hBn i false hA' hB'
    have h2 : edgeCount A B ≤ B.length := by
      rw [edgeCount_comm]
      exact edgeCount_le_left_of_sep hAn i true hB' hA'
    simp only [DMFormula.leafSize, Nat.one_mul]
    exact Nat.mul_le_mul h1 h2
  | or F₁ F₂ ih₁ ih₂ =>
    intro A B hAn hBn hA hB
    let A₁ := A.filter (fun x => F₁.eval x)
    let A₂ := A.filter (fun x => !(F₁.eval x))
    have hA₁ : ∀ x ∈ A₁, F₁.eval x = true := fun x hx => (List.mem_filter.mp hx).2
    have hA₂ : ∀ x ∈ A₂, F₂.eval x = true := by
      intro x hx
      rcases List.mem_filter.mp hx with ⟨hxA, hnf1⟩
      have hor := hA x hxA
      simp only [DMFormula.eval, Bool.not_eq_true'] at hor hnf1
      rw [hnf1] at hor
      simpa using hor
    have hB₁ : ∀ y ∈ B, F₁.eval y = false := by
      intro y hy
      have hor := hB y hy
      simp only [DMFormula.eval, Bool.or_eq_false_iff] at hor
      exact hor.1
    have hB₂ : ∀ y ∈ B, F₂.eval y = false := by
      intro y hy
      have hor := hB y hy
      simp only [DMFormula.eval, Bool.or_eq_false_iff] at hor
      exact hor.2
    have h1 := ih₁ (nodup_filter _ hAn) hBn hA₁ hB₁
    have h2 := ih₂ (nodup_filter _ hAn) hBn hA₂ hB₂
    have hE : edgeCount A B = edgeCount A₁ B + edgeCount A₂ B :=
      (edgeCount_filter_left A B (fun x => F₁.eval x)).symm
    have hLen : A.length = A₁.length + A₂.length :=
      (filter_length_add_not A (fun x => F₁.eval x)).symm
    rw [hE, hLen, DMFormula.leafSize]
    exact khrapchenko_step h1 h2
  | and F₁ F₂ ih₁ ih₂ =>
    intro A B hAn hBn hA hB
    let B₁ := B.filter (fun y => !(F₁.eval y))
    let B₂ := B.filter (fun y => F₁.eval y)
    have hA₁ : ∀ x ∈ A, F₁.eval x = true := by
      intro x hx
      have hand := hA x hx
      simp only [DMFormula.eval, Bool.and_eq_true] at hand
      exact hand.1
    have hA₂ : ∀ x ∈ A, F₂.eval x = true := by
      intro x hx
      have hand := hA x hx
      simp only [DMFormula.eval, Bool.and_eq_true] at hand
      exact hand.2
    have hB₁ : ∀ y ∈ B₁, F₁.eval y = false := by
      intro y hy
      have h := (List.mem_filter.mp hy).2
      simpa using h
    have hB₂ : ∀ y ∈ B₂, F₂.eval y = false := by
      intro y hy
      rcases List.mem_filter.mp hy with ⟨hyB, hf1⟩
      have hand := hB y hyB
      simp only [DMFormula.eval] at hand
      rw [hf1] at hand
      simpa using hand
    have h1 : edgeCount A B₁ * edgeCount A B₁ ≤ F₁.leafSize * B₁.length * A.length := by
      have := ih₁ hAn (nodup_filter _ hBn) hA₁ hB₁
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
    have h2 : edgeCount A B₂ * edgeCount A B₂ ≤ F₂.leafSize * B₂.length * A.length := by
      have := ih₂ hAn (nodup_filter _ hBn) hA₂ hB₂
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
    have hE : edgeCount A B = edgeCount A B₁ + edgeCount A B₂ := by
      rw [edgeCount_comm A B, edgeCount_comm A B₁, edgeCount_comm A B₂]
      have hsum := edgeCount_filter_left B A (fun y => F₁.eval y)
      dsimp only [B₁, B₂]
      omega
    have hLen : B.length = B₁.length + B₂.length := by
      have hsum := filter_length_add_not B (fun y => F₁.eval y)
      dsimp only [B₁, B₂]
      omega
    have hstep := khrapchenko_step h1 h2
    rw [hE, hLen, DMFormula.leafSize]
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hstep

/-! ## 5. Quadratic Formula Lower Bound for Parity: `L(F) ≥ n²` -/

private theorem parity_neighbors_ge {n : Nat} (x : Fin n → Bool) (hx : parity x = true) :
    n ≤ (((allInputs n).filter (fun y => !(parity y))).filter (fun y => diffOneB x y)).length := by
  let B := (allInputs n).filter (fun y => !(parity y))
  calc n = (List.finRange n).length := List.length_finRange.symm
    _ ≤ (B.filter (fun y => diffOneB x y)).length := by
      apply nodup_le_length_of_inj (List.finRange n) (B.filter (fun y => diffOneB x y)) (flip x)
        (List.nodup_finRange n)
      · intro i _
        rw [List.mem_filter]
        refine ⟨?_, diffOneB_eq_true.mpr ⟨i, rfl⟩⟩
        rw [List.mem_filter]
        exact ⟨mem_allInputs _, by simp [parity_flip x i, hx]⟩
      · intro i _ j _ heq
        exact flip_injective x heq

private theorem sum_map_ge_const {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ a ∈ l, c ≤ f a) : c * l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- **Khrapchenko Quadratic Formula Lower Bound for Parity (1971)**:
    Every De Morgan formula `F` computing `PARITY_n` (`n ≥ 1`) has at least `n²` leaves. -/
theorem parity_formula_size_lower_bound {n : Nat} (hn : n ≥ 1) (F : DMFormula n)
    (hcomp : ∀ x, F.eval x = parity x) :
    n * n ≤ F.leafSize := by
  let A := (allInputs n).filter (fun x => parity x)
  let B := (allInputs n).filter (fun y => !(parity y))
  have hAlen : A.length = 2 ^ (n - 1) := parity_true_count hn
  have hBlen : B.length = 2 ^ (n - 1) := parity_false_count hn
  have hE : n * A.length ≤ edgeCount A B :=
    sum_map_ge_const A _ n (fun x hx => parity_neighbors_ge x (List.mem_filter.mp hx).2)
  have hK := khrapchenko_bound F (A := A) (B := B)
    (nodup_filter _ (allInputs_nodup n))
    (nodup_filter _ (allInputs_nodup n))
    (fun x hx => by rw [hcomp x]; exact (List.mem_filter.mp hx).2)
    (fun y hy => by
      rw [hcomp y]
      have h := (List.mem_filter.mp hy).2
      simpa using h)
  have hpow_pos : 0 < 2 ^ (n - 1) * 2 ^ (n - 1) :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hmul : (n * n) * (2 ^ (n - 1) * 2 ^ (n - 1)) ≤
      F.leafSize * (2 ^ (n - 1) * 2 ^ (n - 1)) := by
    calc (n * n) * (2 ^ (n - 1) * 2 ^ (n - 1))
        = (n * A.length) * (n * A.length) := by
          rw [hAlen]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ edgeCount A B * edgeCount A B := Nat.mul_le_mul hE hE
      _ ≤ F.leafSize * A.length * B.length := hK
      _ = F.leafSize * (2 ^ (n - 1) * 2 ^ (n - 1)) := by
          rw [hAlen, hBlen, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul hpow_pos

#print axioms parity_flip
#print axioms parity_dnf_size_lower_bound
#print axioms parity_cnf_size_lower_bound
#print axioms khrapchenko_bound
#print axioms parity_formula_size_lower_bound

end ComplexityTheory.ParityLowerBounds
