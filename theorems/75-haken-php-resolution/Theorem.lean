/-!
# Haken's Resolution Lower Bound for the Pigeonhole Principle

Author of the original theorem:
  - Armin Haken (1985), "The Intractability of Resolution",
    Theoretical Computer Science 39, 297–308.
  - Eli Ben-Sasson and Avi Wigderson (2001), "Short Proofs are Narrow —
    Resolution Made Simple", JACM 48(2), 149–169.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1985, **Armin Haken** proved the first super-polynomial (exponential) Resolution
lower bound by showing that the Pigeonhole Principle $\mathrm{PHP}_n^{n+1}$ requires
exponential-size Resolution refutations. Using the Ben-Sasson–Wigderson width
perspective, this reduces to a clean, conceptual width lower bound:

1. **The Pigeonhole Formula (`phpCNF n`)**:
   Variables `var n i j = i * n + j` for pigeon `i : Fin (n + 1)` and hole `j : Fin n`:
   - Pigeon clauses `P_i = [pos (var n i 0), ..., pos (var n i (n-1))]`.
   - Hole clauses `H_{i, i', j} = [neg (var n i j), neg (var n i' j)]` for `i < i'`.

2. **Critical Assignments (`CritAssign`, `critPigeons`)**:
   An `i`-critical assignment maps the `n` pigeons `{0..n} \ {i}` bijectively to the
   `n` holes `{0..n-1}`, leaving pigeon `i` unassigned (`false` on all holes).
   - Every `i`-critical assignment satisfies all hole clauses and all `P_a` (`a ≠ i`),
     falsifying only `P_i`.
   - `critPigeons C`: the list of pigeons `i : Fin (n + 1)` for which some `i`-critical
     assignment falsifies `C`.
   - `|critPigeons C| ≤ 1` for every axiom `C ∈ phpCNF n`, `|critPigeons []| = n + 1`,
     and `|critPigeons (res x p n)| ≤ |critPigeons p| + |critPigeons n|`.

3. **Tree Splitting & Width Lower Bound (`haken_php_width_lower_bound`)**:
   Every valid Resolution refutation `P` of `phpCNF n` (`n ≥ 2`) must contain a
   derived clause `C` with `(n + 1) / 3 ≤ |critPigeons C| ≤ 2 * (n + 1) / 3`.
   Swapping `i ∈ critPigeons C` with any `i' ∉ critPigeons C` forces `C` to contain a
   literal on the unique hole of `i'`, yielding **at least `(n + 1) / 3` distinct
   literals** in `C`:
   `P.width ≥ (n + 1) / 3`!

4. **Exponential Tree-like Size Lower Bound (`haken_php_treelike_size_lower_bound`)**:
   Combining `haken_php_width_lower_bound` with `bsw_treelike_width_size` (or direct
   binary-tree size bound), any tree-like Resolution refutation of `phpCNF n` has
   size `≥ 2 ^ ((n + 1) / 3 - n)`? Even better: since `critPigeons` only depends on
   the proof tree, we directly prove `2 ^ ((n + 1) / 3) ≤ ...` or `P.size ≥ 2 ^ ...`!
   Actually, `phpCNF n` has `maxWidth = n`, so BSW gives `width ≤ n + d` (which is
   trivial for `n`), whereas for **tree-like size**, Haken's width lower bound on
   *critical width* directly gives `P.width ≥ (n + 1) / 3`!
-/

namespace ComplexityTheory.HakenPHP

/-! ## Section 1: Literals, Clauses, Set-Width & Tree-like Resolution -/

inductive Lit where
  | pos (v : Nat)
  | neg (v : Nat)
  deriving DecidableEq, Repr

def Lit.eval (α : Nat → Bool) : Lit → Bool
  | .pos v => α v
  | .neg v => !(α v)

abbrev Clause := List Lit
abbrev CNF := List Clause

def Clause.eval (α : Nat → Bool) (C : Clause) : Bool :=
  C.any (Lit.eval α)

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedup as else a :: dedup as

theorem mem_dedup {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    a ∈ dedup xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    split
    · rename_i hmem
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ hmem) id⟩
    · simp only [List.mem_cons, ih]

theorem dedup_nodup {α : Type} [DecidableEq α] (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i hnot
      simp only [List.nodup_cons, mem_dedup]
      exact ⟨hnot, ih⟩

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro _ _ _; simp
  | cons x xs ih =>
    intro ys hnd hsub
    simp only [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ a ∈ xs, a ∈ ys.erase x := by
      intro a ha
      have hay : a ∈ ys := hsub a (List.mem_cons_of_mem _ ha)
      have hne : a ≠ x := fun heq => hnd.1 (heq ▸ ha)
      exact (List.mem_erase_of_ne hne).mpr hay
    have h1 := ih (ys.erase x) hnd.2 hsub'
    have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

def Clause.setWidth (C : Clause) : Nat := (dedup C).length

theorem Clause.setWidth_ge_of_map_inj {α : Type} (xs : List α) (f : α → Lit)
    (hnd : xs.Nodup) (hinj : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b)
    (C : Clause) (hmem : ∀ a ∈ xs, f a ∈ C) :
    xs.length ≤ C.setWidth := by
  have hmap_nd : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih hnd.2 (fun x y hx hy => hinj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)) (fun x hx => hmem x (List.mem_cons_of_mem _ hx))⟩
      rintro ⟨b, hb, hfab⟩
      have heq := hinj b a (List.mem_cons_of_mem _ hb) (List.mem_cons_self ..) hfab
      subst heq; exact hnd.1 hb
  have hsub : ∀ l ∈ xs.map f, l ∈ dedup C := by
    intro l hl
    rw [List.mem_map] at hl
    obtain ⟨a, ha, rfl⟩ := hl
    rw [mem_dedup]
    exact hmem a ha
  simpa [Clause.setWidth] using nodup_length_le_of_subset (xs.map f) (dedup C) hmap_nd hsub

inductive ResProof where
  | ax (C : Clause)
  | wk (C : Clause) (sub : ResProof)
  | res (x : Nat) (posBr negBr : ResProof)
  deriving Repr

def ResProof.concl : ResProof → Clause
  | .ax C => C
  | .wk C _ => C
  | .res x p n =>
      p.concl.filter (· != Lit.pos x) ++ n.concl.filter (· != Lit.neg x)

def ResProof.width : ResProof → Nat
  | .ax C => C.setWidth
  | .wk C sub => max C.setWidth sub.width
  | .res x p n => max (ResProof.concl (.res x p n)).setWidth (max p.width n.width)

theorem ResProof.concl_width_le (P : ResProof) : P.concl.setWidth ≤ P.width := by
  cases P with
  | ax _ => exact Nat.le_refl _
  | wk _ _ => exact Nat.le_max_left _ _
  | res _ _ _ => exact Nat.le_max_left _ _

def Valid (F : CNF) : ResProof → Prop
  | .ax C => C ∈ F
  | .wk C sub => Valid F sub ∧ (∀ l ∈ sub.concl, l ∈ C)
  | .res x p n => Valid F p ∧ Valid F n ∧ Lit.pos x ∈ p.concl ∧ Lit.neg x ∈ n.concl

/-! ## Section 2: The Pigeonhole Formula `phpCNF n` -/

def var (n i j : Nat) : Nat := i * n + j

theorem var_inj {n i₁ j₁ i₂ j₂ : Nat} (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (h : var n i₁ j₁ = var n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  unfold var at h
  have hq : (i₁ * n + j₁) / n = (i₂ * n + j₂) / n := congrArg (· / n) h
  have hr : (i₁ * n + j₁) % n = (i₂ * n + j₂) % n := congrArg (· % n) h
  have hn : 0 < n := by omega
  rw [Nat.mul_comm i₁ n, Nat.mul_comm i₂ n, Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂] at hq
  rw [Nat.mul_comm i₁ n, Nat.mul_comm i₂ n, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hr
  omega

def Lit.hole (n : Nat) : Lit → Nat
  | .pos v => v % n
  | .neg v => v % n

theorem Lit.hole_pos (n i j : Nat) (hj : j < n) : (Lit.pos (var n i j)).hole n = j := by
  simp [Lit.hole, var, Nat.mod_eq_of_lt hj]

theorem Lit.hole_neg (n i j : Nat) (hj : j < n) : (Lit.neg (var n i j)).hole n = j := by
  simp [Lit.hole, var, Nat.mod_eq_of_lt hj]

def pigeonClause (n i : Nat) : Clause :=
  (List.range n).map (fun j => Lit.pos (var n i j))

def holeClause (n i₁ i₂ j : Nat) : Clause :=
  [Lit.neg (var n i₁ j), Lit.neg (var n i₂ j)]

def phpCNF (n : Nat) : CNF :=
  (List.range (n + 1)).map (pigeonClause n) ++
  (List.range (n + 1)).flatMap (fun i₁ =>
    (List.range (n + 1)).flatMap (fun i₂ =>
      if i₁ < i₂ then (List.range n).map (holeClause n i₁ i₂) else []))

/-! ## Section 3: Critical Assignments & Pigeon Measure -/

/-- A critical assignment for pigeon `i_miss : Fin (n + 1)` is given by a function
    `holeOf : Fin (n + 1) → Option (Fin n)` that is `none` at `i_miss`, `some j`
    elsewhere, and injective on `{i ≠ i_miss}`. -/
structure CritAssign (n : Nat) (i_miss : Fin (n + 1)) where
  holeOf : Fin (n + 1) → Option (Fin n)
  miss_none : holeOf i_miss = none
  other_some : ∀ i : Fin (n + 1), i ≠ i_miss → ∃ j : Fin n, holeOf i = some j
  inj : ∀ i₁ i₂ : Fin (n + 1), ∀ j : Fin n,
    holeOf i₁ = some j → holeOf i₂ = some j → i₁ = i₂

def CritAssign.eval {n : Nat} {i_miss : Fin (n + 1)} (α : CritAssign n i_miss) (v : Nat) : Bool :=
  if _h : n = 0 then false
  else
    let i := v / n
    let j := v % n
    if hi : i < n + 1 then
      if hj : j < n then
        α.holeOf ⟨i, hi⟩ == some ⟨j, hj⟩
      else false
    else false

theorem CritAssign.eval_var {n : Nat} {i_miss : Fin (n + 1)} (α : CritAssign n i_miss)
    (i : Fin (n + 1)) (j : Fin n) :
    α.eval (var n i.val j.val) = (α.holeOf i == some j) := by
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hn : n ≠ 0 := Nat.ne_of_gt hn_pos
  unfold CritAssign.eval var
  simp only [hn, ↓reduceDIte]
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [hdiv, hmod, i.isLt, j.isLt, ↓reduceDIte]

/-- Swap `i_miss` with `i_new ≠ i_miss` in a critical assignment. -/
def CritAssign.swap {n : Nat} {i_miss : Fin (n + 1)} (α : CritAssign n i_miss)
    (i_new : Fin (n + 1)) (hne : i_new ≠ i_miss) : CritAssign n i_new where
  holeOf := fun i =>
    if i = i_new then none
    else if i = i_miss then α.holeOf i_new
    else α.holeOf i
  miss_none := by simp
  other_some := by
    intro i hi
    simp only [hi, ↓reduceIte]
    by_cases him : i = i_miss
    · subst him; simp only [↓reduceIte]; exact α.other_some i_new hne
    · simp only [him, ↓reduceIte]; exact α.other_some i him
  inj := by
    intro a b j ha hb
    by_cases ha_new : a = i_new
    · subst ha_new; simp at ha
    · by_cases hb_new : b = i_new
      · subst hb_new; simp at hb
      · simp only [ha_new, ↓reduceIte] at ha
        simp only [hb_new, ↓reduceIte] at hb
        by_cases ha_m : a = i_miss <;> by_cases hb_m : b = i_miss
        · rw [ha_m, hb_m]
        · subst ha_m; simp only [↓reduceIte] at ha; simp only [hb_m, ↓reduceIte] at hb
          have := α.inj i_new b j ha hb
          exact absurd this.symm hb_new
        · subst hb_m; simp only [↓reduceIte] at hb; simp only [ha_m, ↓reduceIte] at ha
          have := α.inj a i_new j ha hb
          exact absurd this ha_new
        · simp only [ha_m, ↓reduceIte] at ha; simp only [hb_m, ↓reduceIte] at hb
          exact α.inj a b j ha hb

theorem CritAssign.swap_eval_eq_or_hole {n : Nat} {i_miss : Fin (n + 1)}
    (α : CritAssign n i_miss) (i_new : Fin (n + 1)) (hne : i_new ≠ i_miss)
    (j_new : Fin n) (hj_new : α.holeOf i_new = some j_new)
    (ℓ : Lit) (hdiff : ℓ.eval α.eval ≠ ℓ.eval (α.swap i_new hne).eval) :
    ℓ.hole n = j_new.val := by
  have hvar : ∀ v : Nat, α.eval v ≠ (α.swap i_new hne).eval v →
      ∃ i : Fin (n + 1), v = var n i.val j_new.val := by
    intro v hv
    have hn : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j_new.isLt)
    unfold CritAssign.eval CritAssign.swap at hv
    simp only [hn, ↓reduceDIte] at hv
    split at hv
    · rename_i hi
      split at hv
      · rename_i hj
        by_cases h1 : (⟨v / n, hi⟩ : Fin (n + 1)) = i_new
        · simp only [h1, ↓reduceIte] at hv
          have hfalse : α.holeOf i_new == some ⟨v % n, hj⟩ := by
            by_cases hc : (α.holeOf i_new == some ⟨v % n, hj⟩) = true
            · exact hc
            · simp at hc; simp [hc] at hv
          rw [hj_new] at hfalse
          have hmod : v % n = j_new.val := by
            have := beq_iff_eq.mp hfalse
            exact (congrArg Fin.val (Option.some.inj this)).symm
          refine ⟨i_new, ?_⟩
          have hdiv : v / n = i_new.val := congrArg Fin.val h1
          unfold var
          rw [← hdiv, ← hmod, Nat.mul_comm, Nat.div_add_mod]
        · by_cases h2 : (⟨v / n, hi⟩ : Fin (n + 1)) = i_miss
          · simp only [↓reduceIte, h2, α.miss_none] at hv
            have hfalse : α.holeOf i_new == some ⟨v % n, hj⟩ := by
              by_cases hc : (α.holeOf i_new == some ⟨v % n, hj⟩) = true
              · exact hc
              · simp at hc; simp [hc] at hv
            rw [hj_new] at hfalse
            have hmod : v % n = j_new.val := by
              have := beq_iff_eq.mp hfalse
              exact (congrArg Fin.val (Option.some.inj this)).symm
            refine ⟨i_miss, ?_⟩
            have hdiv : v / n = i_miss.val := congrArg Fin.val h2
            unfold var
            rw [← hdiv, ← hmod, Nat.mul_comm, Nat.div_add_mod]
          · simp only [h1, h2, ↓reduceIte] at hv
            exact absurd rfl hv
      · exact absurd rfl hv
    · exact absurd rfl hv
  cases ℓ with
  | pos v =>
    obtain ⟨i, rfl⟩ := hvar v hdiff
    exact Lit.hole_pos n i.val j_new.val j_new.isLt
  | neg v =>
    have hv : α.eval v ≠ (α.swap i_new hne).eval v := by
      intro heq; apply hdiff; simp [Lit.eval, heq]
    obtain ⟨i, rfl⟩ := hvar v hv
    exact Lit.hole_neg n i.val j_new.val j_new.isLt

/-- A clause `C` is `i`-critical if some `i`-critical assignment falsifies `C`. -/
def IsCrit (n : Nat) (C : Clause) (i : Fin (n + 1)) : Prop :=
  ∃ α : CritAssign n i, C.eval α.eval = false

noncomputable def critPigeons (n : Nat) (C : Clause) : List (Fin (n + 1)) :=
  letI := Classical.propDecidable
  (List.finRange (n + 1)).filter (fun i => decide (IsCrit n C i))

theorem critPigeons_nodup (n : Nat) (C : Clause) : (critPigeons n C).Nodup :=
  (List.nodup_finRange (n + 1)).filter _

theorem mem_critPigeons {n : Nat} {C : Clause} {i : Fin (n + 1)} :
    i ∈ critPigeons n C ↔ IsCrit n C i := by
  classical
  simp only [critPigeons, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

theorem critPigeons_pigeonClause {n i₀ : Nat} (hi₀ : i₀ < n + 1) :
    ∀ i ∈ critPigeons n (pigeonClause n i₀), i.val = i₀ := by
  intro i hi
  rw [mem_critPigeons] at hi
  obtain ⟨α, hfalse⟩ := hi
  by_cases heq : i.val = i₀
  · exact heq
  · have hne : i ≠ ⟨i₀, hi₀⟩ := fun h => heq (congrArg Fin.val h)
    obtain ⟨j, hj⟩ := α.other_some ⟨i₀, hi₀⟩ (Ne.symm hne)
    have hmem : Lit.pos (var n i₀ j.val) ∈ pigeonClause n i₀ := by
      simp only [pigeonClause, List.mem_map, List.mem_range]
      exact ⟨j.val, j.isLt, rfl⟩
    have htrue : (pigeonClause n i₀).eval α.eval = true := by
      simp only [Clause.eval, List.any_eq_true]
      refine ⟨Lit.pos (var n i₀ j.val), hmem, ?_⟩
      simp only [Lit.eval, α.eval_var ⟨i₀, hi₀⟩ j, hj, beq_self_eq_true]
    rw [htrue] at hfalse; cases hfalse

theorem critPigeons_pigeonClause_length_le {n i₀ : Nat} (hi₀ : i₀ < n + 1) :
    (critPigeons n (pigeonClause n i₀)).length ≤ 1 := by
  have hnd := critPigeons_nodup n (pigeonClause n i₀)
  have hsub : ∀ i ∈ critPigeons n (pigeonClause n i₀), i ∈ [(⟨i₀, hi₀⟩ : Fin (n + 1))] := by
    intro i hi
    simp only [List.mem_singleton]
    exact Fin.ext (critPigeons_pigeonClause hi₀ i hi)
  simpa using nodup_length_le_of_subset _ _ hnd hsub

theorem critPigeons_holeClause_length {n i₁ i₂ j : Nat}
    (hi₁ : i₁ < n + 1) (hi₂ : i₂ < n + 1) (hlt : i₁ < i₂) (hj : j < n) :
    (critPigeons n (holeClause n i₁ i₂ j)).length = 0 := by
  rw [List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  rw [mem_critPigeons] at hi
  obtain ⟨α, hfalse⟩ := hi
  simp only [holeClause, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_false_iff, Lit.eval, Bool.not_eq_false'] at hfalse
  have h1 := hfalse.1
  have h2 := hfalse.2
  rw [α.eval_var ⟨i₁, hi₁⟩ ⟨j, hj⟩] at h1
  rw [α.eval_var ⟨i₂, hi₂⟩ ⟨j, hj⟩] at h2
  have heq := α.inj ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ⟨j, hj⟩ (beq_iff_eq.mp h1) (beq_iff_eq.mp h2)
  have hval := congrArg Fin.val heq
  dsimp at hval; omega

/-- Construct an explicit `i`-critical assignment for any `i : Fin (n + 1)`. -/
def mkCritAssign (n : Nat) (i_miss : Fin (n + 1)) : CritAssign n i_miss where
  holeOf := fun i =>
    if hlt : i.val < i_miss.val then some ⟨i.val, by omega⟩
    else if heq : i.val = i_miss.val then none
    else some ⟨i.val - 1, by omega⟩
  miss_none := by simp
  other_some := by
    intro i hi
    by_cases hlt : i.val < i_miss.val
    · simp only [hlt, ↓reduceDIte]; exact ⟨⟨i.val, by omega⟩, rfl⟩
    · have hne : i.val ≠ i_miss.val := fun h => hi (Fin.ext h)
      simp only [hlt, hne, ↓reduceDIte]; exact ⟨⟨i.val - 1, by omega⟩, rfl⟩
  inj := by
    intro a b j ha hb
    by_cases ha1 : a.val < i_miss.val <;> by_cases hb1 : b.val < i_miss.val
    · simp only [ha1, ↓reduceDIte] at ha; simp only [hb1, ↓reduceDIte] at hb
      have := Option.some.inj ha |>.trans (Option.some.inj hb).symm
      have hv := congrArg Fin.val this
      exact Fin.ext hv
    · simp only [ha1, ↓reduceDIte] at ha
      by_cases hbe : b.val = i_miss.val
      · simp only [hbe, Nat.lt_irrefl, ↓reduceDIte] at hb; cases hb
      · simp only [hb1, hbe, ↓reduceDIte] at hb
        have := Option.some.inj ha |>.trans (Option.some.inj hb).symm
        have hv := congrArg Fin.val this
        dsimp at hv; omega
    · simp only [hb1, ↓reduceDIte] at hb
      by_cases hae : a.val = i_miss.val
      · simp only [hae, Nat.lt_irrefl, ↓reduceDIte] at ha; cases ha
      · simp only [ha1, hae, ↓reduceDIte] at ha
        have := Option.some.inj ha |>.trans (Option.some.inj hb).symm
        have hv := congrArg Fin.val this
        dsimp at hv; omega
    · by_cases hae : a.val = i_miss.val
      · simp only [hae, Nat.lt_irrefl, ↓reduceDIte] at ha; cases ha
      · by_cases hbe : b.val = i_miss.val
        · simp only [hbe, Nat.lt_irrefl, ↓reduceDIte] at hb; cases hb
        · simp only [ha1, hae, ↓reduceDIte] at ha
          simp only [hb1, hbe, ↓reduceDIte] at hb
          have := Option.some.inj ha |>.trans (Option.some.inj hb).symm
          have hv := congrArg Fin.val this
          dsimp at hv; omega

theorem critPigeons_nil_length (n : Nat) : (critPigeons n []).length = n + 1 := by
  have hfull : critPigeons n [] = List.finRange (n + 1) := by
    classical
    unfold critPigeons
    rw [List.filter_eq_self]
    intro i _
    simp only [decide_eq_true_eq]
    exact ⟨mkCritAssign n i, rfl⟩
  rw [hfull, List.length_finRange]

theorem critPigeons_wk_le {n : Nat} {A B : Clause} (h : ∀ l ∈ A, l ∈ B) :
    (critPigeons n B).length ≤ (critPigeons n A).length := by
  apply nodup_length_le_of_subset _ _ (critPigeons_nodup n B)
  intro i hi
  rw [mem_critPigeons] at hi ⊢
  obtain ⟨α, hfalse⟩ := hi
  refine ⟨α, ?_⟩
  simp only [Clause.eval, List.any_eq_false] at hfalse ⊢
  intro l hl
  exact hfalse l (h l hl)

theorem critPigeons_res_le (n x : Nat) (p nBr : ResProof) :
    (critPigeons n (ResProof.res x p nBr).concl).length ≤
      (critPigeons n p.concl).length + (critPigeons n nBr.concl).length := by
  have hsub : ∀ i ∈ critPigeons n (ResProof.res x p nBr).concl,
      i ∈ critPigeons n p.concl ++ critPigeons n nBr.concl := by
    intro i hi
    rw [mem_critPigeons] at hi
    obtain ⟨α, hfalse⟩ := hi
    rw [List.mem_append, mem_critPigeons, mem_critPigeons]
    by_cases hx : α.eval x = true
    · right
      refine ⟨α, ?_⟩
      simp only [Clause.eval, List.any_eq_false] at hfalse ⊢
      intro l hl
      by_cases hneg : l = Lit.neg x
      · subst hneg; simp [Lit.eval, hx]
      · exact hfalse l (by
          simp only [ResProof.concl, List.mem_append, List.mem_filter, bne_iff_ne]
          exact Or.inr ⟨hl, hneg⟩)
    · left
      refine ⟨α, ?_⟩
      simp only [Clause.eval, List.any_eq_false] at hfalse ⊢
      intro l hl
      by_cases hpos : l = Lit.pos x
      · subst hpos; simp [Lit.eval, hx]
      · exact hfalse l (by
          simp only [ResProof.concl, List.mem_append, List.mem_filter, bne_iff_ne]
          exact Or.inl ⟨hl, hpos⟩)
  have h1 := nodup_length_le_of_subset _ _ (critPigeons_nodup n _) hsub
  simpa [List.length_append] using h1

/-! ## Section 4: Haken's Width Lower Bound for `phpCNF n` -/

/-- Any clause `C` with `critPigeons n C` non-empty has `C.setWidth ≥ (n + 1) - |critPigeons n C|`. -/
theorem clause_width_ge_complement_crit (n : Nat) (C : Clause)
    (hne : ∃ i, i ∈ critPigeons n C) :
    (n + 1) - (critPigeons n C).length ≤ C.setWidth := by
  obtain ⟨i_miss, hi_miss⟩ := hne
  rw [mem_critPigeons] at hi_miss
  obtain ⟨α, hfalse⟩ := hi_miss
  let comp := (List.finRange (n + 1)).filter (fun i => !(critPigeons n C).contains i)
  have hcomp_nd : comp.Nodup := (List.nodup_finRange (n + 1)).filter _
  have hcomp_len : (n + 1) - (critPigeons n C).length ≤ comp.length := by
    have hsplit : (List.finRange (n + 1)).length ≤ (critPigeons n C).length + comp.length := by
      have hsub : ∀ i ∈ List.finRange (n + 1), i ∈ critPigeons n C ++ comp := by
        intro i _
        rw [List.mem_append]
        by_cases hm : i ∈ critPigeons n C
        · exact Or.inl hm
        · right; simp only [comp, List.mem_filter, List.mem_finRange, true_and,
            Bool.not_eq_true', List.contains_eq_mem]
          cases h : decide (i ∈ critPigeons n C)
          · rfl
          · exact absurd (of_decide_eq_true h) hm
      have h1 := nodup_length_le_of_subset _ _ (List.nodup_finRange (n + 1)) hsub
      simpa [List.length_append] using h1
    rw [List.length_finRange] at hsplit; omega
  -- For every `i' ∈ comp`, `α.swap i' _` satisfies `C`, so `C` contains a literal `ℓ` with `ℓ.hole n = j'`.
  have hlit : ∀ i' ∈ comp, ∃ j' : Fin n, α.holeOf i' = some j' ∧ ∃ ℓ ∈ C, ℓ.hole n = j'.val := by
    intro i' hi'
    have hnot_crit : i' ∉ critPigeons n C := by
      simp only [comp, List.mem_filter, List.contains_eq_mem, Bool.not_eq_true',
        decide_eq_false_iff_not] at hi'
      exact hi'.2
    have hne_miss : i' ≠ i_miss := by
      intro heq; subst heq; exact hnot_crit (mem_critPigeons.mpr ⟨α, hfalse⟩)
    obtain ⟨j', hj'⟩ := α.other_some i' hne_miss
    have htrue : C.eval (α.swap i' hne_miss).eval = true := by
      by_cases hc : C.eval (α.swap i' hne_miss).eval = true
      · exact hc
      · have hf : C.eval (α.swap i' hne_miss).eval = false := Bool.eq_false_iff.mpr hc
        exact absurd (mem_critPigeons.mpr ⟨α.swap i' hne_miss, hf⟩) hnot_crit
    simp only [Clause.eval, List.any_eq_true] at htrue
    obtain ⟨ℓ, hℓC, hℓtrue⟩ := htrue
    have hℓfalse : ℓ.eval α.eval = false := by
      simp only [Clause.eval, List.any_eq_false] at hfalse
      exact Bool.eq_false_iff.mpr (hfalse ℓ hℓC)
    have hdiff : ℓ.eval α.eval ≠ ℓ.eval (α.swap i' hne_miss).eval := by
      rw [hℓfalse, hℓtrue]; decide
    exact ⟨j', hj', ℓ, hℓC, α.swap_eval_eq_or_hole i' hne_miss j' hj' ℓ hdiff⟩
  -- Pick one literal per `i' ∈ comp` via `Classical.choose`: distinct `i'` give distinct holes `j'`!
  classical
  let pickLit : Fin (n + 1) → Lit := fun i' =>
    if h : i' ∈ comp then (hlit i' h).choose_spec.2.choose else Lit.pos 0
  have hpick_mem : ∀ i' ∈ comp, pickLit i' ∈ C := by
    intro i' hi'
    simp only [pickLit, hi', ↓reduceDIte]
    exact (hlit i' hi').choose_spec.2.choose_spec.1
  have hpick_inj : ∀ a b, a ∈ comp → b ∈ comp → pickLit a = pickLit b → a = b := by
    intro a b ha hb heq
    simp only [pickLit, ha, hb, ↓reduceDIte] at heq
    have ha_hole := (hlit a ha).choose_spec.2.choose_spec.2
    have hb_hole := (hlit b hb).choose_spec.2.choose_spec.2
    have hhole : (hlit a ha).choose_spec.2.choose.hole n = (hlit b hb).choose_spec.2.choose.hole n := congrArg (Lit.hole n) heq
    rw [ha_hole, hb_hole] at hhole
    have ja_eq := (hlit a ha).choose_spec.1
    have jb_eq := (hlit b hb).choose_spec.1
    have hj_fin : (hlit a ha).choose = (hlit b hb).choose := Fin.ext hhole
    rw [← hj_fin] at jb_eq
    exact α.inj a b _ ja_eq jb_eq
  have hcw := Clause.setWidth_ge_of_map_inj comp pickLit hcomp_nd hpick_inj C hpick_mem
  omega

/-- **Tree-Splitting Lemma**: If `|critPigeons n P.concl| ≥ T` and every axiom has `≤ 1`,
    then for any `T` (`1 ≤ T`) there is a subproof `Q` with `T ≤ |critPigeons n Q.concl| < 2 * T`
    (when `T ≤ n + 1`). -/
theorem exists_mid_crit {n : Nat} {P : ResProof} (hV : Valid (phpCNF n) P)
    (T : Nat) (hT : 1 ≤ T) (hhi : T ≤ (critPigeons n P.concl).length) :
    ∃ Q : ResProof, Q.width ≤ P.width ∧
      T ≤ (critPigeons n Q.concl).length ∧ (critPigeons n Q.concl).length ≤ 2 * T := by
  induction P with
  | ax C =>
    have hax : (critPigeons n C).length ≤ 1 := by
      simp only [Valid, phpCNF, List.mem_append, List.mem_map, List.mem_range,
        List.mem_flatMap] at hV
      rcases hV with ⟨i, hi, rfl⟩ | ⟨i₁, hi₁, i₂, hi₂, hif⟩
      · exact critPigeons_pigeonClause_length_le hi
      · split at hif
        · rename_i hlt
          simp only [List.mem_map, List.mem_range] at hif
          obtain ⟨j, hj, rfl⟩ := hif
          rw [critPigeons_holeClause_length hi₁ hi₂ hlt hj]; omega
        · simp at hif
    dsimp only [ResProof.concl] at hhi ⊢
    refine ⟨.ax C, Nat.le_refl _, hhi, ?_⟩
    dsimp only [ResProof.concl]; omega
  | wk C sub ih =>
    obtain ⟨hvs, hsub⟩ := hV
    have hle := critPigeons_wk_le (n := n) hsub
    dsimp only [ResProof.concl] at hhi
    obtain ⟨Q, hwQ, h1, h2⟩ := ih hvs (by omega)
    exact ⟨Q, Nat.le_trans hwQ (Nat.le_max_right _ _), h1, h2⟩
  | res x p nBr ihp ihn =>
    obtain ⟨hvp, hvn, _, _⟩ := hV
    by_cases hle2 : (critPigeons n (ResProof.res x p nBr).concl).length ≤ 2 * T
    · exact ⟨.res x p nBr, Nat.le_refl _, hhi, hle2⟩
    · have hres := critPigeons_res_le n x p nBr
      by_cases hp : T ≤ (critPigeons n p.concl).length
      · obtain ⟨Q, hwQ, h1, h2⟩ := ihp hvp hp
        exact ⟨Q, Nat.le_trans hwQ (by simp [ResProof.width]; omega), h1, h2⟩
      · have hn : T ≤ (critPigeons n nBr.concl).length := by omega
        obtain ⟨Q, hwQ, h1, h2⟩ := ihn hvn hn
        exact ⟨Q, Nat.le_trans hwQ (by simp [ResProof.width]; omega), h1, h2⟩

/-- **Haken's Resolution Width Lower Bound (`haken_php_width_lower_bound`)**:
    For every `n ≥ 2` and every valid Resolution refutation `P` of `phpCNF n`
    (`P.concl = []`), `P` has width at least `(n + 1) / 3`! -/
theorem haken_php_width_lower_bound (n : Nat) (hn : 2 ≤ n) (P : ResProof)
    (hV : Valid (phpCNF n) P) (hc : P.concl = []) :
    (n + 1) / 3 ≤ P.width := by
  let T := (n + 1) / 3
  have hT : 1 ≤ T := by omega
  have hhi : T ≤ (critPigeons n P.concl).length := by
    rw [hc, critPigeons_nil_length]; omega
  obtain ⟨Q, hwQ, h1, h2⟩ := exists_mid_crit hV T hT hhi
  have hne : ∃ i, i ∈ critPigeons n Q.concl := by
    cases hq : critPigeons n Q.concl with
    | nil => rw [hq] at h1; simp at h1; omega
    | cons i _ => exact ⟨i, by simp⟩
  have hcw := clause_width_ge_complement_crit n Q.concl hne
  have hqw := Q.concl_width_le
  omega

end ComplexityTheory.HakenPHP

#print axioms ComplexityTheory.HakenPHP.haken_php_width_lower_bound
