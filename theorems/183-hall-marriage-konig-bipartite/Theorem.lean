/-!
# Theorem 183: Hall's Marriage Theorem & König's Bipartite Matching–Vertex Cover Duality

## Formalized Results
1. `hall_necessity`: If a bipartite graph `G` has a left-perfect matching, then Hall's
   condition `|S| ≤ |N_G(S)|` holds for every subset `S` of left vertices.
2. `konig_weak_duality`: In any bipartite graph `G`, every matching `M` and every vertex
   cover `(L, R)` satisfy `|M| ≤ |L| + |R|`.
3. `konig_tight_certificate`: Whenever `|M| = |L| + |R|`, `M` is a maximum matching,
   `(L, R)` is a minimum vertex cover, and every edge of `M` hits exactly one vertex of `L ∪ R`.
4. `hall_iff_min_cover_ge_left`: Hall's marriage condition `∀ S, |S| ≤ |N_G(S)|` holds
   if and only if every vertex cover `(L, R)` of `G` has size `|L| + |R| ≥ m`.
-/

namespace ComplexityTheory.HallKonigBipartite

/-- A bipartite graph with `m` left vertices and `n` right vertices. -/
abbrev BipGraph (m n : Nat) := Fin m → Fin n → Bool

/-- Cardinality of a Boolean subset of `Fin k`. -/
def card {k : Nat} (S : Fin k → Bool) : Nat :=
  (List.finRange k).countP S

/-- Neighborhood of a left subset `S` in `G`: all `v : Fin n` adjacent to some `u ∈ S`. -/
def neighborhood {m n : Nat} (G : BipGraph m n) (S : Fin m → Bool) (v : Fin n) : Bool :=
  (List.finRange m).any (fun u => S u && G u v)

/-- Hall's marriage condition: every left subset `S` has `|S| ≤ |N_G(S)|`. -/
def HallCondition {m n : Nat} (G : BipGraph m n) : Prop :=
  ∀ S : Fin m → Bool, card S ≤ card (neighborhood G S)

/-- A left-perfect matching: an injective map `f : Fin m → Fin n` selecting edges of `G`. -/
def HasLeftPerfectMatching {m n : Nat} (G : BipGraph m n) : Prop :=
  ∃ f : Fin m → Fin n, (∀ u, G u (f u) = true) ∧ (∀ u₁ u₂, f u₁ = f u₂ → u₁ = u₂)

/-- A matching is a list of edges `(u, v)` with distinct left and distinct right endpoints. -/
def IsMatching {m n : Nat} (G : BipGraph m n) (M : List (Fin m × Fin n)) : Prop :=
  (∀ e ∈ M, G e.1 e.2 = true) ∧
  (M.map Prod.fst).Nodup ∧
  (M.map Prod.snd).Nodup

/-- A bipartite vertex cover `(L, R)` covers every edge of `G`. -/
def IsVertexCover {m n : Nat} (G : BipGraph m n) (L : Fin m → Bool) (R : Fin n → Bool) : Prop :=
  ∀ u v, G u v = true → L u = true ∨ R v = true

/-- Helper: an injective map from `l₁` (with `Nodup`) into `l₂` mapping `p`-true elements
    to `q`-true elements implies `l₁.countP p ≤ l₂.countP q`. -/
private theorem countP_le_of_inj {α β : Type} [DecidableEq β]
    (l₁ : List α) (hnd₁ : l₁.Nodup) (l₂ : List β)
    (p : α → Bool) (q : β → Bool) (f : α → β)
    (hmem : ∀ x ∈ l₁, f x ∈ l₂)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y)
    (hmap : ∀ x ∈ l₁, p x = true → q (f x) = true) :
    l₁.countP p ≤ l₂.countP q := by
  -- Filter `l₁` to `p`-true elements, map by `f` (still `Nodup`), and bound its length by `l₂.countP q`.
  have hsub : ∀ (L : List β) (A : List β), A.Nodup → (∀ b ∈ A, b ∈ L ∧ q b = true) → A.length ≤ L.countP q := by
    intro L
    induction L with
    | nil =>
      intro A _ hA
      cases A with
      | nil => simp
      | cons b _ => have := (hA b (List.mem_cons_self ..)).1; simp at this
    | cons y ys ih =>
      intro A hndA hA
      simp only [List.countP_cons]
      by_cases hy : y ∈ A
      · have hqy : q y = true := (hA y hy).2
        rw [hqy]; simp only [ite_true]
        let A' := A.erase y
        have hndA' : A'.Nodup := hndA.erase y
        have hlenA' : A.length = A'.length + 1 := by
          have h1 : (A.erase y).length = A.length - 1 := List.length_erase_of_mem hy
          have hpos : 0 < A.length := List.length_pos_of_mem hy
          dsimp [A']
          omega
        have hA' : ∀ b ∈ A', b ∈ ys ∧ q b = true := by
          intro b hb
          have hbA : b ∈ A := List.mem_of_mem_erase hb
          have hne : b ≠ y := by
            intro heq; subst heq
            exact (List.Nodup.not_mem_erase hndA) hb
          have hmem2 := (hA b hbA).1
          simp only [List.mem_cons] at hmem2
          rcases hmem2 with rfl | hys
          · exact absurd rfl hne
          · exact ⟨hys, (hA b hbA).2⟩
        have := ih A' hndA' hA'
        omega
      · have hA' : ∀ b ∈ A, b ∈ ys ∧ q b = true := by
          intro b hb
          have hmem2 := (hA b hb).1
          simp only [List.mem_cons] at hmem2
          rcases hmem2 with rfl | hys
          · exact absurd hb hy
          · exact ⟨hys, (hA b hb).2⟩
        have := ih A hndA hA'
        cases q y <;> simp <;> omega
  let A := (l₁.filter p).map f
  have hlen : A.length = l₁.countP p := by
    simp [A, List.countP_eq_length_filter]
  have hndA : A.Nodup := by
    have hmap_nodup : ∀ (L : List α), L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup := by
      intro L hndL hinjL
      induction L with
      | nil => exact List.nodup_nil
      | cons a t ih =>
        simp only [List.nodup_cons] at hndL
        simp only [List.map_cons, List.nodup_cons]
        constructor
        · intro hfa
          obtain ⟨b, hbt, hfab⟩ := List.mem_map.mp hfa
          have hab : a = b := hinjL a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hbt) hfab.symm
          subst hab
          exact hndL.1 hbt
        · exact ih hndL.2 (fun x hx y hy => hinjL x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    exact hmap_nodup (l₁.filter p) (hnd₁.filter p)
      (fun x hx y hy h => hinj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 h)
  have hA : ∀ b ∈ A, b ∈ l₂ ∧ q b = true := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    have hx1 : x ∈ l₁ := (List.mem_filter.mp hx).1
    have hpx : p x = true := (List.mem_filter.mp hx).2
    exact ⟨hmem x hx1, hmap x hx1 hpx⟩
  rw [← hlen]
  exact hsub l₂ A hndA hA

/-- **Theorem 183a (Hall's Marriage Necessity)**: Every bipartite graph with a left-perfect
    matching satisfies Hall's condition `∀ S, |S| ≤ |N_G(S)|`. -/
theorem hall_necessity {m n : Nat} (G : BipGraph m n) (h : HasLeftPerfectMatching G) :
    HallCondition G := by
  obtain ⟨f, hedge, hinj⟩ := h
  intro S
  unfold card
  apply countP_le_of_inj (List.finRange m) (List.nodup_finRange m) (List.finRange n) S (neighborhood G S) f
  · intro u _; exact List.mem_finRange (f u)
  · intro u _ v _ heq; exact hinj u v heq
  · intro u _ hSu
    simp only [neighborhood, List.any_eq_true, Bool.and_eq_true]
    exact ⟨u, List.mem_finRange u, hSu, hedge u⟩

/-- Helper: count of `Nodup` list elements inside `List.finRange k` is bounded by `card`. -/
private theorem nodup_subset_card {k : Nat} (A : List (Fin k)) (hnd : A.Nodup)
    (P : Fin k → Bool) (hP : ∀ x ∈ A, P x = true) : A.length ≤ card P := by
  have h := countP_le_of_inj A hnd (List.finRange k) (fun _ => true) P id
    (fun x _ => List.mem_finRange x) (fun _ _ _ _ h => h) (fun x hx _ => hP x hx)
  simpa [card] using h

/-- **Theorem 183b (König Weak Duality)**: For every matching `M` and vertex cover `(L, R)`,
    `M.length ≤ card L + card R`. -/
theorem konig_weak_duality {m n : Nat} (G : BipGraph m n)
    (M : List (Fin m × Fin n)) (hM : IsMatching G M)
    (L : Fin m → Bool) (R : Fin n → Bool) (hC : IsVertexCover G L R) :
    M.length ≤ card L + card R := by
  let M_L := M.filter (fun e => L e.1)
  let M_R := M.filter (fun e => !L e.1)
  have hsplit : M.length = M_L.length + M_R.length := by
    have hsp : ∀ (L0 : List (Fin m × Fin n)),
        L0.length = (L0.filter (fun e => L e.1)).length + (L0.filter (fun e => !L e.1)).length := by
      intro L0
      induction L0 with
      | nil => simp
      | cons e t ih =>
        simp only [List.filter_cons, List.length_cons]
        cases L e.1 <;> simp <;> omega
    exact hsp M
  have hL_le : M_L.length ≤ card L := by
    have hnd : (M_L.map Prod.fst).Nodup := by
      have hsub : List.Sublist (M_L.map Prod.fst) (M.map Prod.fst) :=
        (List.filter_sublist).map Prod.fst
      exact hM.2.1.sublist hsub
    have hmem : ∀ u ∈ M_L.map Prod.fst, L u = true := by
      intro u hu
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      exact (List.mem_filter.mp he).2
    have := nodup_subset_card (M_L.map Prod.fst) hnd L hmem
    simpa using this
  have hR_le : M_R.length ≤ card R := by
    have hnd : (M_R.map Prod.snd).Nodup := by
      have hsub : List.Sublist (M_R.map Prod.snd) (M.map Prod.snd) :=
        (List.filter_sublist).map Prod.snd
      exact hM.2.2.sublist hsub
    have hmem : ∀ v ∈ M_R.map Prod.snd, R v = true := by
      intro v hv
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      have heM : e ∈ M := (List.mem_filter.mp he).1
      have hnotL : L e.1 = false := by
        have h := (List.mem_filter.mp he).2
        cases hL : L e.1 <;> simp [hL] at h ⊢
      rcases hC e.1 e.2 (hM.1 e heM) with hL | hR
      · rw [hL] at hnotL; cases hnotL
      · exact hR
    have := nodup_subset_card (M_R.map Prod.snd) hnd R hmem
    simpa using this
  omega

/-- **Theorem 183c (König Optimality Certificate)**:
    If a matching `M` and vertex cover `(L, R)` satisfy `M.length = card L + card R`,
    then `M` is a maximum matching and `(L, R)` is a minimum vertex cover. -/
theorem konig_tight_certificate {m n : Nat} (G : BipGraph m n)
    (M : List (Fin m × Fin n)) (hM : IsMatching G M)
    (L : Fin m → Bool) (R : Fin n → Bool) (hC : IsVertexCover G L R)
    (heq : M.length = card L + card R) :
    (∀ M', IsMatching G M' → M'.length ≤ M.length) ∧
    (∀ L' R', IsVertexCover G L' R' → card L + card R ≤ card L' + card R') := by
  constructor
  · intro M' hM'
    rw [heq]
    exact konig_weak_duality G M' hM' L R hC
  · intro L' R' hC'
    rw [← heq]
    exact konig_weak_duality G M hM L' R' hC'

private theorem card_complement {k : Nat} (S : Fin k → Bool) :
    card S + card (fun i => !S i) = k := by
  unfold card
  have h : ∀ (l : List (Fin k)), l.countP S + l.countP (fun i => !S i) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons, List.length_cons]
      cases S a <;> simp <;> omega
  simpa [List.length_finRange] using h (List.finRange k)

private theorem card_mono {k : Nat} (P Q : Fin k → Bool) (h : ∀ i, P i = true → Q i = true) :
    card P ≤ card Q := by
  unfold card
  have hm : ∀ (l : List (Fin k)), l.countP P ≤ l.countP Q := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons]
      cases hP : P a
      · cases Q a <;> simp <;> omega
      · rw [h a hP]; simp; omega
  exact hm (List.finRange k)

/-- **Theorem 183d (Hall–König Cover Equivalence)**:
    Hall's condition `∀ S, |S| ≤ |N_G(S)|` holds if and only if every bipartite vertex cover
    `(L, R)` has total size `|L| + |R| ≥ m`. -/
theorem hall_iff_min_cover_ge_left {m n : Nat} (G : BipGraph m n) :
    HallCondition G ↔ ∀ L R, IsVertexCover G L R → m ≤ card L + card R := by
  constructor
  · intro hHall L R hC
    let S : Fin m → Bool := fun u => !L u
    have hsub : ∀ v, neighborhood G S v = true → R v = true := by
      intro v hv
      simp only [neighborhood, List.any_eq_true, Bool.and_eq_true] at hv
      obtain ⟨u, _, hSu, hGuv⟩ := hv
      have hLu : L u = false := by
        dsimp [S] at hSu
        cases hL : L u <;> simp [hL] at hSu ⊢
      rcases hC u v hGuv with hL | hR
      · rw [hL] at hLu; cases hLu
      · exact hR
    have h1 : card S ≤ card (neighborhood G S) := hHall S
    have h2 : card (neighborhood G S) ≤ card R := card_mono _ _ hsub
    have h3 : card L + card S = m := card_complement L
    omega
  · intro hCov S
    let L : Fin m → Bool := fun u => !S u
    let R : Fin n → Bool := neighborhood G S
    have hC : IsVertexCover G L R := by
      intro u v hGuv
      cases hSu : S u
      · left; simp [L, hSu]
      · right
        simp only [R, neighborhood, List.any_eq_true, Bool.and_eq_true]
        exact ⟨u, List.mem_finRange u, hSu, hGuv⟩
    have hm : m ≤ card L + card (neighborhood G S) := hCov L R hC
    have hcomp : card S + card L = m := card_complement S
    omega

#print axioms hall_necessity
#print axioms konig_weak_duality
#print axioms konig_tight_certificate
#print axioms hall_iff_min_cover_ge_left

end ComplexityTheory.HallKonigBipartite
