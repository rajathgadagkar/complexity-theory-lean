/-
  Theorem 144: Lovász Local Lemma & Moser–Tardos Entropy Compression (1975 / 2010)
  ================================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes both the classical probabilistic and algorithmic Lovász Local Lemma:
    1. `symmetric_lll_existence` (Erdős–Lovász 1975):
       Over any finite nonempty probability space `Fin Ω`, given `m` bad events
       `A : Fin m → Fin Ω → Bool` with dependency graph of maximum degree `≤ d`
       and individual probabilities satisfying the sharp symmetric LLL condition
       `(d + 1)^(d + 1) * |A i| ≤ d^d * Ω` (equivalently `p ≤ d^d / (d+1)^(d+1)`,
       implied by `e * p * (d + 1) ≤ 1`), there exists an outcome `ω : Fin Ω`
       avoiding ALL `m` bad events simultaneously (`∀ i, A i ω = false`).
    2. `moser_tardos_entropy_compression` (Moser 2009 / Moser–Tardos 2010):
       If every `T`-step non-terminating resampling trace injects into a
       compressed transcript space of size strictly less than the input randomness
       space, then there exists a random tape on which the resampling algorithm
       terminates in fewer than `T` steps with a valid witness.
-/

namespace ComplexityTheory.LovaszLocalLemma

/-- Count of outcomes in `Fin Ω` satisfying Boolean predicate `P`. -/
def eventCount {Ω : Nat} (P : Fin Ω → Bool) : Nat :=
  (List.finRange Ω).foldl (fun acc ω => if P ω then acc + 1 else acc) 0

/-- Event that all bad events in list `S` are avoided (`⋂_{j ∈ S} ¬A j`). -/
def avoidAll {m Ω : Nat} (A : Fin m → Fin Ω → Bool) (S : List (Fin m)) (ω : Fin Ω) : Bool :=
  S.all (fun j => !A j ω)

theorem eventCount_mono {Ω : Nat} (P Q : Fin Ω → Bool)
    (h : ∀ ω, P ω = true → Q ω = true) :
    eventCount P ≤ eventCount Q := by
  unfold eventCount
  have aux : ∀ (l : List (Fin Ω)) (a b : Nat), a ≤ b →
      l.foldl (fun acc ω => if P ω then acc + 1 else acc) a ≤
      l.foldl (fun acc ω => if Q ω then acc + 1 else acc) b := by
    intro l; induction l with
    | nil => intro _ _ hab; exact hab
    | cons ω rest ih =>
      intro a b hab; simp only [List.foldl_cons]
      cases hP : P ω
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hQ : Q ω
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih a b hab
        · simp only [↓reduceIte]; exact ih a (b + 1) (by omega)
      · have hQ := h ω hP
        simp only [hQ, ↓reduceIte]; exact ih (a + 1) (b + 1) (by omega)
  exact aux (List.finRange Ω) 0 0 (Nat.le_refl 0)

theorem eventCount_split {Ω : Nat} (P Q : Fin Ω → Bool) :
    eventCount (fun ω => P ω && Q ω) + eventCount (fun ω => (!P ω) && Q ω) = eventCount Q := by
  unfold eventCount
  have aux : ∀ (l : List (Fin Ω)) (a b c : Nat), a + b = c →
      l.foldl (fun acc ω => if (P ω && Q ω) then acc + 1 else acc) a +
      l.foldl (fun acc ω => if ((!P ω) && Q ω) then acc + 1 else acc) b =
      l.foldl (fun acc ω => if Q ω then acc + 1 else acc) c := by
    intro l; induction l with
    | nil => intro _ _ _ h; exact h
    | cons ω rest ih =>
      intro a b c h; simp only [List.foldl_cons]
      cases P ω <;> cases Q ω <;> simp only [Bool.false_and, Bool.true_and, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> exact ih _ _ _ (by omega)
  exact aux (List.finRange Ω) 0 0 0 rfl

theorem eventCount_all_true {Ω : Nat} : eventCount (fun _ : Fin Ω => true) = Ω := by
  unfold eventCount
  have aux : ∀ (l : List (Fin Ω)) (a : Nat),
      l.foldl (fun acc _ => acc + 1) a = a + l.length := by
    intro l; induction l with
    | nil => intro a; simp
    | cons _ rest ih => intro a; simp only [List.foldl_cons, List.length_cons]; rw [ih]; omega
  have h := aux (List.finRange Ω) 0
  simp only [Nat.zero_add, List.length_finRange] at h
  exact h

theorem eventCount_pos_exists {Ω : Nat} {P : Fin Ω → Bool} (hpos : 0 < eventCount P) :
    ∃ ω : Fin Ω, P ω = true := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ ω : Fin Ω, P ω = false := by
    intro ω; cases h : P ω
    · rfl
    · exact absurd ⟨ω, h⟩ hno
  unfold eventCount at hpos
  have h0 : ∀ (l : List (Fin Ω)), l.foldl (fun acc ω => if P ω then acc + 1 else acc) 0 = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons ω rest ih => simp only [List.foldl_cons, hall ω, Bool.false_eq_true, ↓reduceIte]; exact ih
  rw [h0] at hpos; omega

/-- Helper: filter `S` into neighbors and non-neighbors of `i`. -/
theorem avoidAll_split_filter {m Ω : Nat} (A : Fin m → Fin Ω → Bool)
    (p : Fin m → Bool) (S : List (Fin m)) (ω : Fin Ω) :
    avoidAll A S ω = (avoidAll A (S.filter p) ω && avoidAll A (S.filter (fun j => !p j)) ω) := by
  unfold avoidAll
  induction S with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.all_cons, ih]
      cases A a ω <;> cases (rest.filter p).all (fun j => !A j ω) <;>
        cases (rest.filter (fun j => !p j)).all (fun j => !A j ω) <;> rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_cons, ih]
      cases A a ω <;> cases (rest.filter p).all (fun j => !A j ω) <;>
        cases (rest.filter (fun j => !p j)).all (fun j => !A j ω) <;> rfl

/-- **Symmetric Lovász Local Lemma — Inductive Conditional Bound & Existence (1975)**:
    Let `A : Fin m → Fin Ω → Bool` be `m` bad events on a finite nonempty probability
    space `Fin Ω`, with dependency predicate `dep : Fin m → Fin m → Bool` such that:
      - Every event `i` has at most `d` neighbors (`(List.finRange m).filter (dep i) |>.length ≤ d`).
      - Every event `i` is mutually independent of all non-neighbors: for any `Nodup`
        list `T` of non-neighbors of `i`,
        `eventCount (A i && avoidAll A T) * Ω = eventCount (A i) * eventCount (avoidAll A T)`.
      - The sharp symmetric LLL condition holds:
        `(d + 1)^(d + 1) * eventCount (A i) ≤ d^d * Ω` for all `i`.
    Then `0 < eventCount (avoidAll A (List.finRange m))`, so there exists `ω : Fin Ω`
    such that `A i ω = false` for ALL `i : Fin m`. -/
theorem symmetric_lll_existence {m Ω d : Nat} (hΩ : 0 < Ω) (hd : 1 ≤ d)
    (A : Fin m → Fin Ω → Bool) (dep : Fin m → Fin m → Bool)
    (hdeg : ∀ i : Fin m, ((List.finRange m).filter (fun j => dep i j)).length ≤ d)
    (hind : ∀ (i : Fin m) (T : List (Fin m)), T.Nodup → (∀ j ∈ T, dep i j = false) →
      eventCount (fun ω => A i ω && avoidAll A T ω) * Ω =
      eventCount (A i) * eventCount (avoidAll A T))
    (hlll : ∀ i : Fin m, (d + 1) ^ (d + 1) * eventCount (A i) ≤ d ^ d * Ω) :
    ∃ ω : Fin Ω, ∀ i : Fin m, A i ω = false := by
  -- Strong induction on `k = S.length`:
  -- For every `Nodup` list `S` of length `≤ k`,
  --   (1) `0 < eventCount (avoidAll A S)`
  --   (2) For every `i ∉ S`, `(d + 1) * eventCount (A i && avoidAll A S) ≤ eventCount (avoidAll A S)`.
  have hfilter_le_d : ∀ (i : Fin m) (S : List (Fin m)), S.Nodup →
      (S.filter (fun j => dep i j)).length ≤ d := by
    intro i S hnd
    have hsub : ∀ x ∈ S.filter (fun j => dep i j), x ∈ (List.finRange m).filter (fun j => dep i j) := by
      intro x hx
      rw [List.mem_filter] at hx ⊢
      exact ⟨List.mem_finRange x, hx.2⟩
    have hnd_sub : ∀ (l₁ l₂ : List (Fin m)), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁; induction l₁ with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro l₂ hnd1 hsub1; rw [List.nodup_cons] at hnd1
        obtain ⟨p, q, rfl⟩ := List.append_of_mem (hsub1 a List.mem_cons_self)
        have hsub' : ∀ z ∈ t, z ∈ p ++ q := by
          intro z hz
          have hm := hsub1 z (List.mem_cons_of_mem a hz)
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          rcases hm with hp | rfl | hq
          · exact Or.inl hp
          · exact absurd hz hnd1.1
          · exact Or.inr hq
        have := ih (p ++ q) hnd1.2 hsub'
        simp only [List.length_cons, List.length_append] at this ⊢; omega
    exact Nat.le_trans (hnd_sub _ _ (hnd.filter _) hsub) (hdeg i)
  have hinduct : ∀ k : Nat, ∀ S : List (Fin m), S.Nodup → S.length ≤ k →
      0 < eventCount (avoidAll A S) ∧
      ∀ i : Fin m, i ∉ S →
        (d + 1) * eventCount (fun ω => A i ω && avoidAll A S ω) ≤ eventCount (avoidAll A S) := by
    intro k
    induction k with
    | zero =>
      intro S _ hlen
      have hS : S = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hS
      have havoid_nil : avoidAll A [] = (fun _ => true) := rfl
      rw [havoid_nil, eventCount_all_true]
      refine ⟨hΩ, fun i _ => ?_⟩
      have hrew : (fun ω => A i ω && true) = A i := by funext ω; simp
      rw [hrew]
      -- From `(d + 1)^(d + 1) * eventCount (A i) ≤ d^d * Ω ≤ (d + 1)^d * Ω`, cancel `(d + 1)^d > 0`
      have hpow_le : d ^ d ≤ (d + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ d) d
      have hpow_pos : 0 < (d + 1) ^ d := Nat.pow_pos (by omega)
      have h1 := hlll i
      rw [Nat.pow_succ, Nat.mul_assoc] at h1
      have h2 : d ^ d * Ω ≤ (d + 1) ^ d * Ω := Nat.mul_le_mul_right Ω hpow_le
      have h3 : (d + 1) ^ d * ((d + 1) * eventCount (A i)) ≤ (d + 1) ^ d * Ω := Nat.le_trans h1 h2
      exact Nat.le_of_mul_le_mul_left h3 hpow_pos
    | succ k ih =>
      intro S hnd hlen
      -- Part 1: `0 < eventCount (avoidAll A S)`
      have hposS : 0 < eventCount (avoidAll A S) := by
        cases S with
        | nil =>
          have : avoidAll A [] = (fun _ => true) := rfl
          rw [this, eventCount_all_true]; exact hΩ
        | cons a rest =>
          rw [List.nodup_cons] at hnd
          simp only [List.length_cons] at hlen
          obtain ⟨hpos_r, hcond_r⟩ := ih rest hnd.2 (by omega)
          have ha := hcond_r a hnd.1
          have hsplit := eventCount_split (A a) (avoidAll A rest)
          have hrew : (fun ω => (!A a ω) && avoidAll A rest ω) = avoidAll A (a :: rest) := rfl
          rw [hrew] at hsplit
          -- `(d + 1) * count(A a && rest) ≤ count(rest)` and `d ≥ 1` gives `count(¬A a && rest) > 0`
          have hmul : d * eventCount (avoidAll A rest) ≤ (d + 1) * eventCount (avoidAll A (a :: rest)) := by
            have h1 : (d + 1) * eventCount (fun ω => A a ω && avoidAll A rest ω) +
                (d + 1) * eventCount (avoidAll A (a :: rest)) =
                (d + 1) * eventCount (avoidAll A rest) := by
              rw [← Nat.mul_add, hsplit]
            have h2 : (d + 1) * eventCount (avoidAll A rest) =
                d * eventCount (avoidAll A rest) + eventCount (avoidAll A rest) := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          have hdpos : 0 < d * eventCount (avoidAll A rest) := Nat.mul_pos hd hpos_r
          by_cases h0 : eventCount (avoidAll A (a :: rest)) = 0
          · rw [h0, Nat.mul_zero] at hmul; omega
          · omega
      refine ⟨hposS, fun i hi => ?_⟩
      -- Partition `S` into `S₁ = S.filter (dep i)` (size `r ≤ d`) and `S₂ = S.filter (!dep i)`
      let S₁ := S.filter (fun j => dep i j)
      let S₂ := S.filter (fun j => !dep i j)
      have hS₁_len : S₁.length ≤ d := hfilter_le_d i S hnd
      have hS₂_nd : S₂.Nodup := hnd.filter _
      have hS₂_nondep : ∀ j ∈ S₂, dep i j = false := by
        intro j hj; have := (List.mem_filter.mp hj).2; simp_all
      -- Numerator bound: `count(A i && avoid S) ≤ count(A i && avoid S₂)`
      have hnum : eventCount (fun ω => A i ω && avoidAll A S ω) ≤
          eventCount (fun ω => A i ω && avoidAll A S₂ ω) := by
        apply eventCount_mono
        intro ω hω
        rw [avoidAll_split_filter A (fun j => dep i j) S ω] at hω
        simp only [Bool.and_eq_true] at hω ⊢
        exact ⟨hω.1, hω.2.2⟩
      -- Denominator chain bound: `d^(S₁.length) * count(avoid S₂) ≤ (d + 1)^(S₁.length) * count(avoid S)`
      have hchain : ∀ (L : List (Fin m)), L.Nodup → (∀ j ∈ L, j ∉ S₂) →
          (L.length + S₂.length ≤ S.length) →
          d ^ L.length * eventCount (avoidAll A S₂) ≤
          (d + 1) ^ L.length * eventCount (avoidAll A (L ++ S₂)) := by
        intro L
        induction L with
        | nil => intro _ _ _; simp
        | cons a rest ihL =>
          intro hndL hdisj hlenL
          rw [List.nodup_cons] at hndL
          simp only [List.length_cons] at hlenL ⊢
          have hrec := ihL hndL.2 (fun j hj => hdisj j (List.mem_cons_of_mem a hj)) (by omega)
          have hsub_len : (rest ++ S₂).length ≤ k := by rw [List.length_append]; omega
          have hsub_nd : (rest ++ S₂).Nodup := by
            rw [List.nodup_append]
            exact ⟨hndL.2, hS₂_nd, fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) (hxy ▸ hy)⟩
          have ha_not : a ∉ rest ++ S₂ := by
            rw [List.mem_append, not_or]
            exact ⟨hndL.1, hdisj a List.mem_cons_self⟩
          have ha_cond := (ih (rest ++ S₂) hsub_nd hsub_len).2 a ha_not
          have hsplit := eventCount_split (A a) (avoidAll A (rest ++ S₂))
          have hrew : (fun ω => (!A a ω) && avoidAll A (rest ++ S₂) ω) =
              avoidAll A ((a :: rest) ++ S₂) := rfl
          rw [hrew] at hsplit
          have hstep : d * eventCount (avoidAll A (rest ++ S₂)) ≤
              (d + 1) * eventCount (avoidAll A ((a :: rest) ++ S₂)) := by
            have h1 : (d + 1) * eventCount (fun ω => A a ω && avoidAll A (rest ++ S₂) ω) +
                (d + 1) * eventCount (avoidAll A ((a :: rest) ++ S₂)) =
                (d + 1) * eventCount (avoidAll A (rest ++ S₂)) := by
              rw [← Nat.mul_add, hsplit]
            have h2 : (d + 1) * eventCount (avoidAll A (rest ++ S₂)) =
                d * eventCount (avoidAll A (rest ++ S₂)) + eventCount (avoidAll A (rest ++ S₂)) := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (d ^ rest.length) d,
              Nat.mul_assoc d (d ^ rest.length), Nat.mul_assoc ((d + 1) ^ rest.length) (d + 1)]
          have hmul1 := Nat.mul_le_mul_left d hrec
          have hmul2 := Nat.mul_le_mul_left ((d + 1) ^ rest.length) hstep
          have hcomm : d * ((d + 1) ^ rest.length * eventCount (avoidAll A (rest ++ S₂))) =
              (d + 1) ^ rest.length * (d * eventCount (avoidAll A (rest ++ S₂))) := by
            rw [← Nat.mul_assoc, Nat.mul_comm d ((d + 1) ^ rest.length), Nat.mul_assoc]
          rw [hcomm] at hmul1
          exact Nat.le_trans hmul1 hmul2
      -- Verify `avoidAll A (S₁ ++ S₂) = avoidAll A S`
      have happ_eq : avoidAll A (S₁ ++ S₂) = avoidAll A S := by
        funext ω
        rw [avoidAll_split_filter A (fun j => dep i j) S ω]
        unfold avoidAll; rw [List.all_append]
      have hS₁_disj : ∀ j ∈ S₁, j ∉ S₂ := by
        intro j hj1 hj2
        have h1 := (List.mem_filter.mp hj1).2
        have h2 := (List.mem_filter.mp hj2).2
        simp_all
      have hfilter_sum_all : ∀ (L : List (Fin m)),
          (L.filter (fun j => dep i j)).length + (L.filter (fun j => !dep i j)).length = L.length := by
        intro L; induction L with
        | nil => rfl
        | cons a rest ihs =>
          simp only [List.filter_cons, List.length_cons]
          cases dep i a <;> simp <;> omega
      have hfilter_sum : S₁.length + S₂.length = S.length := hfilter_sum_all S
      have hden := hchain S₁ (hnd.filter _) hS₁_disj (by omega)
      rw [happ_eq] at hden
      -- Scale `hden` from `S₁.length` to `d`: since `d ≤ d + 1`, `d^d * count(S₂) ≤ (d+1)^d * count(S)`
      have hden_d : d ^ d * eventCount (avoidAll A S₂) ≤ (d + 1) ^ d * eventCount (avoidAll A S) := by
        have hgap : d ^ (d - S₁.length) ≤ (d + 1) ^ (d - S₁.length) :=
          Nat.pow_le_pow_left (Nat.le_succ d) _
        have h1 := Nat.mul_le_mul_left (d ^ (d - S₁.length)) hden
        have h2 : d ^ (d - S₁.length) * ((d + 1) ^ S₁.length * eventCount (avoidAll A S)) ≤
            (d + 1) ^ (d - S₁.length) * ((d + 1) ^ S₁.length * eventCount (avoidAll A S)) :=
          Nat.mul_le_mul_right _ hgap
        have h3 := Nat.le_trans h1 h2
        rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_add,
            Nat.sub_add_cancel hS₁_len] at h3
        exact h3
      -- Combine: `(d + 1)^(d + 1) * Ω * count(A i && S) ≤ (d + 1)^(d + 1) * Ω * count(A i && S₂)`
      --   `= (d + 1)^(d + 1) * count(A i) * count(S₂) ≤ d^d * Ω * count(S₂) ≤ (d + 1)^d * Ω * count(S)`
      have hind_eq := hind i S₂ hS₂_nd hS₂_nondep
      have hstep1 : (d + 1) ^ (d + 1) * (eventCount (fun ω => A i ω && avoidAll A S ω) * Ω) ≤
          (d + 1) ^ (d + 1) * (eventCount (fun ω => A i ω && avoidAll A S₂ ω) * Ω) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right Ω hnum)
      rw [hind_eq] at hstep1
      have hstep2 : (d + 1) ^ (d + 1) * (eventCount (A i) * eventCount (avoidAll A S₂)) ≤
          (d ^ d * Ω) * eventCount (avoidAll A S₂) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (hlll i)
      have hstep3 : (d ^ d * Ω) * eventCount (avoidAll A S₂) ≤
          ((d + 1) ^ d * Ω) * eventCount (avoidAll A S) := by
        have hl : (d ^ d * Ω) * eventCount (avoidAll A S₂) = Ω * (d ^ d * eventCount (avoidAll A S₂)) := by
          rw [Nat.mul_comm (d ^ d) Ω, Nat.mul_assoc]
        have hr : ((d + 1) ^ d * Ω) * eventCount (avoidAll A S) = Ω * ((d + 1) ^ d * eventCount (avoidAll A S)) := by
          rw [Nat.mul_comm ((d + 1) ^ d) Ω, Nat.mul_assoc]
        rw [hl, hr]
        exact Nat.mul_le_mul_left Ω hden_d
      have htot := Nat.le_trans hstep1 (Nat.le_trans hstep2 hstep3)
      -- Cancel `((d + 1)^d * Ω) > 0`
      have hfac_pos : 0 < (d + 1) ^ d * Ω := Nat.mul_pos (Nat.pow_pos (by omega)) hΩ
      have hlhs_rew : (d + 1) ^ (d + 1) * (eventCount (fun ω => A i ω && avoidAll A S ω) * Ω) =
          ((d + 1) ^ d * Ω) * ((d + 1) * eventCount (fun ω => A i ω && avoidAll A S ω)) := by
        rw [Nat.pow_succ, Nat.mul_assoc ((d + 1) ^ d) (d + 1),
            Nat.mul_comm (eventCount (fun ω => A i ω && avoidAll A S ω)) Ω,
            Nat.mul_left_comm (d + 1) Ω (eventCount (fun ω => A i ω && avoidAll A S ω)),
            ← Nat.mul_assoc ((d + 1) ^ d) Ω]
      rw [hlhs_rew] at htot
      exact Nat.le_of_mul_le_mul_left htot hfac_pos
  have hpos_all := (hinduct m (List.finRange m) (List.nodup_finRange m) (by simp)).1
  obtain ⟨ω, hω⟩ := eventCount_pos_exists hpos_all
  refine ⟨ω, fun i => ?_⟩
  unfold avoidAll at hω
  rw [List.all_eq_true] at hω
  have hi := hω i (List.mem_finRange i)
  cases hAi : A i ω <;> simp_all

/-- **Moser–Tardos Entropy Compression Termination Core (2009 / 2010)**:
    If every non-terminating `T`-step resampling run on a random tape `r : Fin R`
    can be injectively encoded into a compressed transcript space `Fin C` with `C < R`,
    then there exists at least one random tape `r : Fin R` on which the resampling
    algorithm terminates in fewer than `T` steps. -/
theorem moser_tardos_entropy_compression {R C : Nat} (hcomp : C < R)
    (terminates : Fin R → Prop)
    (encode : (r : Fin R) → ¬ terminates r → Fin C)
    (hinj : ∀ r₁ r₂ (h₁ : ¬ terminates r₁) (h₂ : ¬ terminates r₂),
      encode r₁ h₁ = encode r₂ h₂ → r₁ = r₂) :
    ∃ r : Fin R, terminates r := by
  apply Classical.byContradiction
  intro hno
  have hnt : ∀ r : Fin R, ¬ terminates r := fun r ht => hno ⟨r, ht⟩
  let f : Fin R → Fin C := fun r => encode r (hnt r)
  have hfinj : ∀ r₁ r₂, f r₁ = f r₂ → r₁ = r₂ := fun r₁ r₂ h => hinj r₁ r₂ (hnt r₁) (hnt r₂) h
  have hnd : ((List.finRange R).map f).Nodup := by
    have aux : ∀ (l : List (Fin R)), l.Nodup → (l.map f).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hm; rw [List.mem_map] at hm
        obtain ⟨b, hb, hfb⟩ := hm
        have := hfinj b a hfb; subst this; exact hnd.1 hb
    exact aux (List.finRange R) (List.nodup_finRange R)
  have hle : ∀ (l₁ l₂ : List (Fin C)), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁; induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro l₂ hnd1 hsub
      rw [List.nodup_cons] at hnd1
      obtain ⟨p, q, rfl⟩ := List.append_of_mem (hsub a List.mem_cons_self)
      have hsub' : ∀ z ∈ t, z ∈ p ++ q := by
        intro z hz
        have hm := hsub z (List.mem_cons_of_mem a hz)
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with hp | rfl | hq
        · exact Or.inl hp
        · exact absurd hz hnd1.1
        · exact Or.inr hq
      have := ih (p ++ q) hnd1.2 hsub'
      simp only [List.length_cons, List.length_append] at this ⊢; omega
  have hbad := hle ((List.finRange R).map f) (List.finRange C) hnd (fun z _ => List.mem_finRange z)
  simp only [List.length_map, List.length_finRange] at hbad
  omega

#print axioms symmetric_lll_existence
#print axioms moser_tardos_entropy_compression

end ComplexityTheory.LovaszLocalLemma
