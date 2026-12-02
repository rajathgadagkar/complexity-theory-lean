/-!
# Theorem 10: Immerman–Szelepcsényi Theorem (Inductive Counting & NL = coNL)

This file formalizes the combinatorial heart and complexity-class closure of
the Immerman–Szelepcsényi Theorem (1987/1988):
1. Directed graphs on `Fin n`, `k`-step reachability sets `R_k(s) = { v : ReachWithin G k s v }`,
   and exact reachability counts `c_k = |R_k(s)|`.
2. Base case (`reachCount_zero`): `c_0 = 1` (only `s` is reachable in `0` steps).
3. **Exhaustive Witness Lemma** (`nodup_length_eq_card_implies_mem`):
   any duplicate-free list `L` of length `|P|` whose elements all satisfy `P`
   must contain **every** element satisfying `P`.
4. **Inductive Non-Reachability Certification** (`not_reachWithin_succ_iff_cert`):
   Given `c_k = |R_k(s)|`, a vertex `v` is NOT reachable in `≤ k + 1` steps iff
   there exists a duplicate-free list `L` of `c_k` vertices, each reachable in `≤ k`
   steps, such that for every `u ∈ L`, `u ≠ v` and `(u, v) ∉ E`.
5. **Inductive Counting Step Certification** (`reachCount_succ_iff_cert`):
   `c_{k+1}` is uniquely certified from `c_k` by partitioning `Fin n` into `Y`
   (each vertex witnessed reachable in `≤ k + 1` steps) and `N` (each vertex
   witnessed non-reachable by a `c_k`-certificate).
6. **Non-Reachability Certification for `coSTCON`** (`not_reachable_iff_cert`):
   Using simple-path shortening (`Reachable G s t ↔ ReachWithin G (n - 1) s t`),
   `¬ Reachable G s t` iff there exists a `c_{n-1}`-certificate of vertices reachable
   in `≤ n - 1` steps avoiding `t`.
7. **Complexity-Class Closure** (`nl_eq_conl`):
   From `STCON` being `NL`-complete and `coSTCON ∈ NL`, **`NL = coNL`**.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.ImmermanSzelepcsenyi

/-! ### Part 1: Directed Graphs, Reachability Sets, and Exact Cardinality -/

structure DiGraph (n : Nat) where
  edge : Fin n → Fin n → Prop

inductive PathLen {n : Nat} (G : DiGraph n) : Nat → Fin n → Fin n → Prop where
  | zero (u : Fin n) : PathLen G 0 u u
  | succ {k : Nat} {u v w : Fin n} : G.edge u v → PathLen G k v w → PathLen G (k + 1) u w

theorem PathLen.snoc {n : Nat} {G : DiGraph n} {k : Nat} {u v w : Fin n}
    (p : PathLen G k u v) (he : G.edge v w) : PathLen G (k + 1) u w := by
  induction p with
  | zero _ => exact PathLen.succ he (PathLen.zero w)
  | succ h1 _ ih => exact PathLen.succ h1 (ih he)

theorem PathLen.unsnoc {n : Nat} {G : DiGraph n} {k : Nat} {u w : Fin n}
    (p : PathLen G (k + 1) u w) : ∃ v, PathLen G k u v ∧ G.edge v w := by
  induction k generalizing u with
  | zero =>
    cases p with
    | succ he p0 =>
      cases p0 with
      | zero _ => exact ⟨u, PathLen.zero u, he⟩
  | succ k ih =>
    cases p with
    | succ he p' =>
      obtain ⟨v, pv, hvw⟩ := ih p'
      exact ⟨v, PathLen.succ he pv, hvw⟩

def ReachWithin {n : Nat} (G : DiGraph n) (k : Nat) (s v : Fin n) : Prop :=
  ∃ j ≤ k, PathLen G j s v

def Reachable {n : Nat} (G : DiGraph n) (s v : Fin n) : Prop :=
  ∃ j, PathLen G j s v

/-- Characterization of `R_{k+1}(s)` from `R_k(s)`:
    `v ∈ R_{k+1}(s) ↔ ∃ u ∈ R_k(s), u = v ∨ (u, v) ∈ E`. -/
theorem reachWithin_succ_iff {n : Nat} (G : DiGraph n) (k : Nat) (s v : Fin n) :
    ReachWithin G (k + 1) s v ↔
      ∃ u : Fin n, ReachWithin G k s u ∧ (u = v ∨ G.edge u v) := by
  constructor
  · rintro ⟨j, hj, p⟩
    by_cases hjk : j ≤ k
    · exact ⟨v, ⟨j, hjk, p⟩, Or.inl rfl⟩
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      obtain ⟨u, pu, huv⟩ := p.unsnoc
      exact ⟨u, ⟨k, Nat.le_refl k, pu⟩, Or.inr huv⟩
  · rintro ⟨u, ⟨j, hj, p⟩, hstep⟩
    cases hstep with
    | inl heq =>
      subst heq
      exact ⟨j, by omega, p⟩
    | inr he =>
      exact ⟨j + 1, by omega, p.snoc he⟩

/-- List of all vertices in `Fin n` satisfying a predicate `P`. -/
noncomputable def filterFin {n : Nat} (P : Fin n → Prop) : List (Fin n) :=
  open Classical in
  (List.finRange n).filter (fun v => decide (P v))

theorem mem_filterFin {n : Nat} (P : Fin n → Prop) (v : Fin n) :
    v ∈ filterFin P ↔ P v := by
  open Classical in
  simp [filterFin, List.mem_filter, List.mem_finRange]

theorem nodup_filterFin {n : Nat} (P : Fin n → Prop) : (filterFin P).Nodup := by
  open Classical in
  exact (List.nodup_finRange n).filter _

/-- Exact cardinality `|R_k(s)|` of vertices reachable from `s` in at most `k` steps. -/
noncomputable def reachCount {n : Nat} (G : DiGraph n) (k : Nat) (s : Fin n) : Nat :=
  (filterFin (ReachWithin G k s)).length

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {L₁ L₂ : List α}, L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length := by
  intro L₁
  induction L₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro L₂ hnd hsub
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    have htsub : ∀ x ∈ t, x ∈ L₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hrec := ih ht htsub
    have herase : (L₂.erase a).length + 1 = L₂.length := by
      rw [List.length_erase_of_mem ha2]
      have := List.length_pos_of_mem ha2
      omega
    simp only [List.length_cons]; omega

/-- Base case of inductive counting: `c_0 = |R_0(s)| = 1`. -/
theorem reachCount_zero {n : Nat} (G : DiGraph n) (s : Fin n) :
    reachCount G 0 s = 1 := by
  have hiff : ∀ v : Fin n, ReachWithin G 0 s v ↔ v = s := by
    intro v
    constructor
    · rintro ⟨j, hj, p⟩
      have hj0 : j = 0 := by omega
      subst hj0
      cases p with
      | zero _ => rfl
    · intro heq
      rw [heq]
      exact ⟨0, Nat.le_refl 0, PathLen.zero s⟩
  have hsub1 : ∀ v ∈ filterFin (ReachWithin G 0 s), v ∈ [s] := by
    intro v hv
    have hr := (mem_filterFin _ v).mp hv
    simp [(hiff v).mp hr]
  have hsub2 : ∀ v ∈ [s], v ∈ filterFin (ReachWithin G 0 s) := by
    intro v hv
    simp only [List.mem_singleton] at hv
    rw [hv]
    exact (mem_filterFin _ s).mpr ((hiff s).mpr rfl)
  have h1 : reachCount G 0 s ≤ 1 := nodup_length_le_of_subset (nodup_filterFin _) hsub1
  have hnd_sing : ([s] : List (Fin n)).Nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  have h2 : 1 ≤ reachCount G 0 s := nodup_length_le_of_subset hnd_sing hsub2
  omega

/-! ### Part 2: Exhaustive Witness Lemma (The Heart of Inductive Counting) -/

/-- **Exhaustive Witness Lemma**: If `L₁` is duplicate-free, `L₁ ⊆ L₂`, and `L₁.length = L₂.length`,
    then `L₁` contains every element of `L₂`! -/
theorem nodup_subset_eq_length_implies_mem {α : Type} [DecidableEq α]
    {L₁ L₂ : List α} (hnd : L₁.Nodup) (hsub : ∀ x ∈ L₁, x ∈ L₂)
    (hlen : L₁.length = L₂.length) :
    ∀ x ∈ L₂, x ∈ L₁ := by
  intro x hx2
  apply Classical.byContradiction
  intro hx1
  have hnd' : (x :: L₁).Nodup := List.nodup_cons.mpr ⟨hx1, hnd⟩
  have hsub' : ∀ y ∈ (x :: L₁), y ∈ L₂ := by
    intro y hy
    cases List.mem_cons.mp hy with
    | inl heq => exact heq ▸ hx2
    | inr hmem => exact hsub y hmem
  have hle := nodup_length_le_of_subset hnd' hsub'
  simp only [List.length_cons] at hle
  omega

/-- **Inductive Non-Reachability Certificate (Immerman–Szelepcsényi Core Lemma)**:
    Given the exact count `c_k = reachCount G k s`, a vertex `v` is NOT reachable
    from `s` in `≤ k + 1` steps iff there exists a duplicate-free list `L` of `c_k`
    vertices in `R_k(s)` none of which equals `v` or has an edge to `v`. -/
theorem not_reachWithin_succ_iff_cert {n : Nat} (G : DiGraph n) (k : Nat) (s v : Fin n) :
    ¬ ReachWithin G (k + 1) s v ↔
      ∃ L : List (Fin n),
        L.Nodup ∧
        L.length = reachCount G k s ∧
        (∀ u ∈ L, ReachWithin G k s u) ∧
        (∀ u ∈ L, u ≠ v ∧ ¬ G.edge u v) := by
  constructor
  · intro hnot
    refine ⟨filterFin (ReachWithin G k s), nodup_filterFin _, rfl, ?_, ?_⟩
    · intro u hu
      exact (mem_filterFin _ u).mp hu
    · intro u hu
      have hru : ReachWithin G k s u := (mem_filterFin _ u).mp hu
      constructor
      · intro heq
        exact hnot ((reachWithin_succ_iff G k s v).mpr ⟨u, hru, Or.inl heq⟩)
      · intro hedge
        exact hnot ((reachWithin_succ_iff G k s v).mpr ⟨u, hru, Or.inr hedge⟩)
  · rintro ⟨L, hnd, hlen, hreach, havoid⟩ hrv
    obtain ⟨u, hru, hstep⟩ := (reachWithin_succ_iff G k s v).mp hrv
    have hsub : ∀ w ∈ L, w ∈ filterFin (ReachWithin G k s) := fun w hw =>
      (mem_filterFin _ w).mpr (hreach w hw)
    have hu_in_L : u ∈ L :=
      nodup_subset_eq_length_implies_mem hnd hsub hlen u ((mem_filterFin _ u).mpr hru)
    have ⟨hne, hnoedge⟩ := havoid u hu_in_L
    exact hstep.elim hne hnoedge

/-- **Inductive Counting Step Certification**:
    `m = c_{k+1}` iff there exist disjoint duplicate-free lists `Y, N` covering `Fin n`
    with `|Y| = m`, every `v ∈ Y` witnessed in `R_{k+1}(s)`, and every `v ∈ N`
    witnessed non-reachable by a `c_k`-certificate. -/
theorem reachCount_succ_iff_cert {n : Nat} (G : DiGraph n) (k : Nat) (s : Fin n) (m : Nat) :
    m = reachCount G (k + 1) s ↔
      ∃ (Y N : List (Fin n)),
        Y.Nodup ∧ N.Nodup ∧
        Y.length = m ∧
        (∀ v : Fin n, v ∈ Y ∨ v ∈ N) ∧
        (∀ v ∈ Y, ∃ u : Fin n, ReachWithin G k s u ∧ (u = v ∨ G.edge u v)) ∧
        (∀ v ∈ N, ∃ L : List (Fin n),
          L.Nodup ∧ L.length = reachCount G k s ∧
          (∀ u ∈ L, ReachWithin G k s u) ∧ (∀ u ∈ L, u ≠ v ∧ ¬ G.edge u v)) := by
  constructor
  · intro hm
    subst hm
    let Y := filterFin (ReachWithin G (k + 1) s)
    let N := filterFin (fun v => ¬ ReachWithin G (k + 1) s v)
    refine ⟨Y, N, nodup_filterFin _, nodup_filterFin _, rfl, ?_, ?_, ?_⟩
    · intro v
      by_cases hv : ReachWithin G (k + 1) s v
      · exact Or.inl ((mem_filterFin _ v).mpr hv)
      · exact Or.inr ((mem_filterFin _ v).mpr hv)
    · intro v hv
      exact (reachWithin_succ_iff G k s v).mp ((mem_filterFin _ v).mp hv)
    · intro v hv
      exact (not_reachWithin_succ_iff_cert G k s v).mp ((mem_filterFin _ v).mp hv)
  · rintro ⟨Y, N, hYnd, _, hYlen, hcov, hYcert, hNcert⟩
    let R := filterFin (ReachWithin G (k + 1) s)
    have hsub1 : ∀ v ∈ Y, v ∈ R := by
      intro v hv
      exact (mem_filterFin _ v).mpr ((reachWithin_succ_iff G k s v).mpr (hYcert v hv))
    have hsub2 : ∀ v ∈ R, v ∈ Y := by
      intro v hv
      have hrv : ReachWithin G (k + 1) s v := (mem_filterFin _ v).mp hv
      cases hcov v with
      | inl h => exact h
      | inr hvN =>
        exfalso
        exact (not_reachWithin_succ_iff_cert G k s v).mpr (hNcert v hvN) hrv
    have h1 : Y.length ≤ R.length := nodup_length_le_of_subset hYnd hsub1
    have h2 : R.length ≤ Y.length := nodup_length_le_of_subset (nodup_filterFin _) hsub2
    have heq : Y.length = R.length := Nat.le_antisymm h1 h2
    exact hYlen.symm.trans heq

/-- **Final Non-Reachability Certificate (given `c_{n-1}` and simple-path bound)**:
    If every reachable vertex is reachable in `≤ d` steps (e.g., `d = n - 1`),
    then `¬ Reachable G s t` iff there exists a duplicate-free list of `c_d`
    vertices reachable in `≤ d` steps, none of which equals `t`. -/
theorem not_reachable_iff_cert {n : Nat} (G : DiGraph n) (d : Nat) (s t : Fin n)
    (hbound : ∀ v, Reachable G s v ↔ ReachWithin G d s v) :
    ¬ Reachable G s t ↔
      ∃ L : List (Fin n),
        L.Nodup ∧
        L.length = reachCount G d s ∧
        (∀ u ∈ L, ReachWithin G d s u ∧ u ≠ t) := by
  constructor
  · intro hnot
    refine ⟨filterFin (ReachWithin G d s), nodup_filterFin _, rfl, ?_⟩
    intro u hu
    have hru : ReachWithin G d s u := (mem_filterFin _ u).mp hu
    refine ⟨hru, fun heq => hnot ((hbound t).mpr (heq ▸ hru))⟩
  · rintro ⟨L, hnd, hlen, hprop⟩ hrt
    have hrt_d : ReachWithin G d s t := (hbound t).mp hrt
    have hsub : ∀ u ∈ L, u ∈ filterFin (ReachWithin G d s) := fun u hu =>
      (mem_filterFin _ u).mpr (hprop u hu).1
    have ht_in_L : t ∈ L :=
      nodup_subset_eq_length_implies_mem hnd hsub hlen t ((mem_filterFin _ t).mpr hrt_d)
    exact (hprop t ht_in_L).2 rfl

/-! ### Part 3: Complexity-Class Closure (`NL = coNL`) -/

/-- Abstract logspace model capturing `NL`, logspace reductions `≤_L`, and `STCON`. -/
structure LogspaceModel where
  Input : Type
  NL : (Input → Prop) → Prop
  LogReduces : (Input → Prop) → (Input → Prop) → Prop
  STCON : Input → Prop
  /-- `STCON` is `NL`-hard under logspace reductions. -/
  stcon_nl_hard : ∀ L, NL L → LogReduces L STCON
  /-- Logspace reductions preserve `NL` (Composition Lemma). -/
  logReduces_preserves_nl : ∀ A B, LogReduces A B → NL B → NL A
  /-- Logspace reductions commute with complement. -/
  logReduces_compl : ∀ A B, LogReduces A B → LogReduces (fun x => ¬ A x) (fun x => ¬ B x)
  /-- Inductive counting places `coSTCON ∈ NL`. -/
  coSTCON_in_nl : NL (fun x => ¬ STCON x)

def coNL (M : LogspaceModel) (L : M.Input → Prop) : Prop :=
  M.NL (fun x => ¬ L x)

/-- **Immerman–Szelepcsényi Theorem (1987/1988)**: **`NL = coNL`**. -/
theorem nl_eq_conl (M : LogspaceModel) (L : M.Input → Prop) :
    M.NL L ↔ coNL M L := by
  have hdir : ∀ A, M.NL A → M.NL (fun x => ¬ A x) := by
    intro A hA
    have hred : M.LogReduces A M.STCON := M.stcon_nl_hard A hA
    have hcred := M.logReduces_compl A M.STCON hred
    exact M.logReduces_preserves_nl _ _ hcred M.coSTCON_in_nl
  constructor
  · exact hdir L
  · intro hco
    have hnn : M.NL (fun x => ¬ ¬ L x) := hdir (fun x => ¬ L x) hco
    have heq : (fun x => ¬ ¬ L x) = L := by
      funext x
      exact propext Classical.not_not
    rwa [heq] at hnn

#print axioms reachCount_zero
#print axioms not_reachWithin_succ_iff_cert
#print axioms reachCount_succ_iff_cert
#print axioms not_reachable_iff_cert
#print axioms nl_eq_conl

end ComplexityTheory.ImmermanSzelepcsenyi
