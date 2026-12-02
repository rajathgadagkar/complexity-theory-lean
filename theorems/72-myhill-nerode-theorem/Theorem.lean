/-!
# The Myhill–Nerode Theorem (Exact Characterization of Regular Languages)

Authors of the original theorem:
  - John Myhill (1957), "Finite Automata and the Representation of Events",
    WADD Technical Report 57-624, 112–137.
  - Anil Nerode (1958), "Linear Automaton Transformations",
    Proceedings of the American Mathematical Society 9(4), 541–544.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1957–1958, **John Myhill** and **Anil Nerode** proved the fundamental structural
characterization of regular languages: a language $L \subseteq \Sigma^*$ is recognized
by a finite-state automaton (DFA) **if and only if** the Nerode indistinguishability
relation
$$u \equiv_L v \iff \forall w \in \Sigma^*,\; (u w \in L \leftrightarrow v w \in L)$$
has **finite index** (finitely many equivalence classes), and the number of states in
the **minimal DFA** for $L$ equals the exact index of $\equiv_L$!

We formalize both directions of the Myhill–Nerode Theorem and its canonical
non-regularity application from first principles:

1. **Nerode Equivalence & Right Congruence (`NerodeEq`)**:
   - `nerodeEq_refl`, `nerodeEq_symm`, `nerodeEq_trans`: `NerodeEq L` is an equivalence relation.
   - `nerodeEq_append_right`: `NerodeEq L u v → ∀ a, NerodeEq L (u ++ [a]) (v ++ [a])`.

2. **DFA Lower Bound (`myhill_nerode_lower_bound`)**:
   If a DFA `M` over `Fin n` states recognizes `L`, then any list `ws` of pairwise
   Nerode-inequivalent words (`Pairwise (fun u v => ¬ NerodeEq L u v) ws`) has length
   `ws.length ≤ n`!

3. **Canonical Quotient DFA Construction (`nerode_finite_index_implies_dfa`)**:
   Given any finite list `reps : List (List Alpha)` of Nerode representatives covering all
   words (`∀ u, ∃ i : Fin reps.length, NerodeEq L u reps[i]`), we construct an explicit
   DFA on `Fin reps.length` states that recognizes `L`!

4. **Application: $\{0^k 1^k\}$ is Not Regular (`anbn_not_regular`)**:
   Since `[replicate 0 false, ..., replicate n false]` gives `n + 1` pairwise
   Nerode-inequivalent words for `anbn`, no `n`-state DFA can recognize `{0^k 1^k}`!
-/

namespace ComplexityTheory.MyhillNerode

/-! ## Section 1: Languages, Nerode Equivalence & DFAs -/

def Lang (Alpha : Type) : Type := List Alpha → Bool

/-- **Nerode Indistinguishability (`NerodeEq L u v`)**:
    Two prefixes `u` and `v` are Nerode-equivalent iff no suffix `w` separates them. -/
def NerodeEq {Alpha : Type} (L : Lang Alpha) (u v : List Alpha) : Prop :=
  ∀ w : List Alpha, L (u ++ w) = L (v ++ w)

theorem nerodeEq_refl {Alpha : Type} (L : Lang Alpha) (u : List Alpha) : NerodeEq L u u :=
  fun _ => rfl

theorem nerodeEq_symm {Alpha : Type} (L : Lang Alpha) {u v : List Alpha} (h : NerodeEq L u v) :
    NerodeEq L v u :=
  fun w => (h w).symm

theorem nerodeEq_trans {Alpha : Type} (L : Lang Alpha) {u v z : List Alpha}
    (h1 : NerodeEq L u v) (h2 : NerodeEq L v z) : NerodeEq L u z :=
  fun w => (h1 w).trans (h2 w)

theorem nerodeEq_append_right {Alpha : Type} (L : Lang Alpha) {u v : List Alpha}
    (h : NerodeEq L u v) (a : Alpha) : NerodeEq L (u ++ [a]) (v ++ [a]) := by
  intro w
  simp only [List.append_assoc]
  exact h ([a] ++ w)

/-- Deterministic Finite Automaton over alphabet `Alpha` and `n` states (`Fin n`). -/
structure DFA (Alpha : Type) (n : Nat) where
  start : Fin n
  step : Fin n → Alpha → Fin n
  accept : Fin n → Bool

def DFA.run {Alpha : Type} {n : Nat} (M : DFA Alpha n) (q : Fin n) : List Alpha → Fin n
  | [] => q
  | a :: w => M.run (M.step q a) w

def DFA.accepts {Alpha : Type} {n : Nat} (M : DFA Alpha n) (w : List Alpha) : Bool :=
  M.accept (M.run M.start w)

theorem DFA.run_append {Alpha : Type} {n : Nat} (M : DFA Alpha n) (q : Fin n) (u w : List Alpha) :
    M.run q (u ++ w) = M.run (M.run q u) w := by
  induction u generalizing q with
  | nil => rfl
  | cons a us ih => simp [DFA.run, ih]

/-- Any two words reaching the same DFA state are Nerode-equivalent. -/
theorem dfa_same_state_implies_nerode {Alpha : Type} {n : Nat} (M : DFA Alpha n)
    (L : Lang Alpha) (hM : ∀ w, M.accepts w = L w) {u v : List Alpha}
    (hq : M.run M.start u = M.run M.start v) : NerodeEq L u v := by
  intro w
  rw [← hM (u ++ w), ← hM (v ++ w)]
  simp only [DFA.accepts, DFA.run_append, hq]

/-! ## Section 2: Myhill–Nerode Minimal DFA Lower Bound -/

/-- Helper: `pmap` of an injective function preserves `Nodup`. -/
theorem nodup_pmap_inj {α β : Type} {p : α → Prop} (f : ∀ a, p a → β)
    (hf : ∀ a b ha hb, f a ha = f b hb → a = b) :
    ∀ (xs : List α) (hp : ∀ a ∈ xs, p a), xs.Nodup → (xs.pmap f hp).Nodup := by
  intro xs hp hnd
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.pmap_cons, List.nodup_cons, List.mem_pmap]
    refine ⟨?_, ih _ hnd.2⟩
    rintro ⟨y, hy, hyx⟩
    have heq := hf y x (hp y (List.mem_cons_of_mem _ hy)) (hp x (List.mem_cons_self ..)) hyx
    subst heq; exact hnd.1 hy

/-- Pigeonhole on `Fin n`: any duplicate-free list of `Fin n` has length `≤ n`. -/
theorem fin_nodup_length_le :
    ∀ {n : Nat} (xs : List (Fin n)), xs.Nodup → xs.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro xs _
    cases xs with
    | nil => simp
    | cons x _ => exact Fin.elim0 x
  | succ n ih =>
    intro xs hnd
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let rest := xs.filter (fun x => x != top)
    have hrest_nd : rest.Nodup := hnd.filter _
    have hrest_sub : ∀ x ∈ rest, x.val < n := by
      intro x hx
      rw [List.mem_filter] at hx
      have hne : x ≠ top := by
        intro heq; rw [heq] at hx; simp [top] at hx
      have hlt : x.val < n + 1 := x.isLt
      have hne_val : x.val ≠ n := fun hv => hne (Fin.ext hv)
      omega
    let proj : List (Fin n) := rest.pmap (fun x hx => ⟨x.val, hx⟩) hrest_sub
    have hproj_nd : proj.Nodup :=
      nodup_pmap_inj (fun (x : Fin (n + 1)) (hx : x.val < n) => (⟨x.val, hx⟩ : Fin n))
        (fun a b ha hb heq => Fin.ext (Fin.mk.inj heq)) rest hrest_sub hrest_nd
    have hproj_le : proj.length ≤ n := ih proj hproj_nd
    have hrest_le : rest.length ≤ n := by simpa [proj] using hproj_le
    have hsplit : xs.length ≤ rest.length + 1 := by
      clear ih hrest_nd hrest_sub proj hproj_nd hproj_le hrest_le
      induction xs with
      | nil => simp [rest]
      | cons y ys ihys =>
        simp only [List.nodup_cons] at hnd
        by_cases hy : y = top
        · subst hy
          have hnot : top ∉ ys := hnd.1
          have hfilt : ys.filter (fun x => x != top) = ys := by
            rw [List.filter_eq_self]
            intro a ha; simp [bne_iff_ne]; intro heq; subst heq; exact hnot ha
          simp [rest, hfilt]
        · have hne : (y != top) = true := by simp [bne_iff_ne, hy]
          have h1 := ihys hnd.2
          simp only [rest, List.filter_cons, hne, ↓reduceIte, List.length_cons] at h1 ⊢
          omega
    omega

/-- Helper: mapping `f` over a `Pairwise R` list where `R a b → f a ≠ f b`
    produces a `Nodup` list. -/
theorem nodup_map_of_pairwise {α β : Type} (R : α → α → Prop) (f : α → β) (xs : List α)
    (hpair : xs.Pairwise R) (hinj : ∀ a b, R a b → f a ≠ f b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.pairwise_cons] at hpair
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hpair.2⟩
    rintro ⟨b, hb, hfab⟩
    exact hinj a b (hpair.1 b hb) hfab.symm

/-- **Myhill–Nerode Minimal DFA Lower Bound (`myhill_nerode_lower_bound`)**:
    If `M` is an `n`-state DFA recognizing `L`, then any list `ws` of pairwise
    Nerode-inequivalent words has length `ws.length ≤ n`! -/
theorem myhill_nerode_lower_bound {Alpha : Type} {n : Nat} (M : DFA Alpha n) (L : Lang Alpha)
    (hM : ∀ w, M.accepts w = L w) (ws : List (List Alpha))
    (hpair : ws.Pairwise (fun u v => ¬ NerodeEq L u v)) :
    ws.length ≤ n := by
  have hnd : (ws.map (M.run M.start)).Nodup := by
    apply nodup_map_of_pairwise (fun u v => ¬ NerodeEq L u v) (M.run M.start) ws hpair
    intro a b hnab heq
    exact hnab (dfa_same_state_implies_nerode M L hM heq)
  simpa using fin_nodup_length_le (ws.map (M.run M.start)) hnd

/-! ## Section 3: Canonical Quotient DFA Construction -/

/-- **Myhill–Nerode Quotient DFA (`nerode_finite_index_implies_dfa`)**:
    If `NerodeEq L` has finite index (witnessed by a list `reps` of representatives
    covering every word `u : List Alpha`), then there exists a DFA on `reps.length` states
    recognizing `L`! -/
theorem nerode_finite_index_implies_dfa {Alpha : Type} (L : Lang Alpha)
    (reps : List (List Alpha))
    (hcov : ∀ u : List Alpha, ∃ i : Fin reps.length, NerodeEq L u reps[i]) :
    ∃ M : DFA Alpha reps.length, ∀ w, M.accepts w = L w := by
  classical
  let repIdx : List Alpha → Fin reps.length := fun u => Classical.choose (hcov u)
  have hrep : ∀ u, NerodeEq L u reps[repIdx u] := fun u => Classical.choose_spec (hcov u)
  let M : DFA Alpha reps.length :=
    { start := repIdx []
      step := fun i a => repIdx (reps[i] ++ [a])
      accept := fun i => L reps[i] }
  refine ⟨M, fun w => ?_⟩
  have hrun : ∀ (w : List Alpha) (q : Fin reps.length),
      NerodeEq L (reps[M.run q w]) (reps[q] ++ w) := by
    intro w
    induction w with
    | nil =>
      intro q
      simpa [DFA.run] using nerodeEq_refl L reps[q]
    | cons a as ih =>
      intro q
      simp only [DFA.run]
      have hih := ih (M.step q a)
      have hstep : NerodeEq L reps[M.step q a] (reps[q] ++ [a]) :=
        nerodeEq_symm L (hrep (reps[q] ++ [a]))
      intro z
      have h1 := hih z
      have h2 := hstep (as ++ z)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
      exact h1.trans h2
  have h0 := hrun w M.start []
  have hstart : NerodeEq L reps[M.start] [] := nerodeEq_symm L (hrep [])
  have h1 := hstart w
  simp only [List.append_nil] at h0 h1
  simpa [DFA.accepts, M] using h0.trans h1

/-! ## Section 4: Application — $\{0^k 1^k\}$ is Not Regular -/

/-- The language `anbn = {false^k ++ true^k | k ∈ Nat}`. -/
def anbn (w : List Bool) : Bool :=
  let zeros := w.takeWhile (· == false)
  let rest := w.dropWhile (· == false)
  zeros.length == rest.length && rest.all (· == true)

theorem takeWhile_replicate_false (k i : Nat) :
    (List.replicate k false ++ List.replicate i true).takeWhile (· == false) =
      List.replicate k false := by
  induction k with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => simp [List.replicate_succ]
  | succ k _ =>
    simp [List.replicate_succ]

theorem dropWhile_replicate_false (k i : Nat) :
    (List.replicate k false ++ List.replicate i true).dropWhile (· == false) =
      List.replicate i true := by
  induction k with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => simp [List.replicate_succ]
  | succ k _ =>
    simp [List.replicate_succ]

theorem anbn_replicate_true (k : Nat) :
    anbn (List.replicate k false ++ List.replicate k true) = true := by
  simp only [anbn, takeWhile_replicate_false, dropWhile_replicate_false,
    List.length_replicate, List.all_replicate]
  simp

theorem anbn_replicate_false_ne (i j : Nat) (hij : i < j) :
    anbn (List.replicate j false ++ List.replicate i true) = false := by
  simp only [anbn, takeWhile_replicate_false, dropWhile_replicate_false,
    List.length_replicate, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

/-- **Non-Regularity of $\{0^k 1^k\}$ (`anbn_not_regular`)**:
    No `n`-state DFA recognizes `anbn`. -/
theorem anbn_not_regular (n : Nat) (M : DFA Bool n) :
    ¬ (∀ w, M.accepts w = anbn w) := by
  intro hM
  let ws : List (List Bool) := (List.range (n + 1)).map (fun i => List.replicate i false)
  have hpair : ws.Pairwise (fun u v => ¬ NerodeEq anbn u v) := by
    have hrange : (List.range (n + 1)).Pairwise (· < ·) := List.pairwise_lt_range
    rw [List.pairwise_map]
    refine hrange.imp (fun {i j} hij heq => ?_)
    have h1 := heq (List.replicate i true)
    rw [anbn_replicate_true i, anbn_replicate_false_ne i j hij] at h1
    cases h1
  have hle := myhill_nerode_lower_bound M anbn hM ws hpair
  simp [ws] at hle
  omega

end ComplexityTheory.MyhillNerode

#print axioms ComplexityTheory.MyhillNerode.myhill_nerode_lower_bound
#print axioms ComplexityTheory.MyhillNerode.nerode_finite_index_implies_dfa
#print axioms ComplexityTheory.MyhillNerode.anbn_not_regular
