/-
  Theorem 133: Approximation Algorithms & Gap-Preserving Reductions
  =================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes three pillars of approximation complexity:
    1. Vertex Cover 2-Approximation (`vertex_cover_two_approx`):
       The endpoints of any maximal matching `M` form a vertex cover of size
       `2 * |M| ≤ 2 * OPT(G)`.
    2. Max-Cut 1/2-Approximation (`max_cut_half_approx`):
       Any locally optimal cut cuts at least half of all edges (`2 * cut ≥ |E| ≥ OPT`).
    3. Gap-Preserving Reductions (`gap_reduction_decides_promise`):
       An approximation algorithm beating the target gap ratio `s' / c'`
       decides the source promise gap problem.
-/

namespace ComplexityTheory.ApproximationAndGaps

/-! ### 1. Vertex Cover 2-Approximation via Maximal Matching -/

/-- A vertex cover `C` of edge list `E` hits at least one endpoint of every edge. -/
def IsVertexCover {V : Type} (E : List (V × V)) (C : List V) : Prop :=
  ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C

/-- A matching `M` is a list of vertex-disjoint edges from `E`. -/
inductive IsMatching {V : Type} (E : List (V × V)) : List (V × V) → Prop where
  | nil : IsMatching E []
  | cons {e M} :
      e ∈ E →
      e.1 ≠ e.2 →
      (∀ e' ∈ M, e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) →
      IsMatching E M →
      IsMatching E (e :: M)

/-- The list of all endpoints of a matching `M`. -/
def matchingVertices {V : Type} : List (V × V) → List V
  | [] => []
  | e :: M => e.1 :: e.2 :: matchingVertices M

theorem matchingVertices_length {V : Type} (M : List (V × V)) :
    (matchingVertices M).length = 2 * M.length := by
  induction M with
  | nil => rfl
  | cons e M ih => simp [matchingVertices, ih]; omega



/-- Clean version: `C` covers `M` directly, giving `M.length ≤ C.length`. -/
theorem matching_le_cover_of_matching {V : Type} [DecidableEq V] {E M : List (V × V)}
    (hM : IsMatching E M) (C : List V) (hC : IsVertexCover M C) :
    M.length ≤ C.length := by
  have remove_one : ∀ (v : V) (l : List V), v ∈ l →
      ∃ l' : List V, l'.length + 1 = l.length ∧ ∀ x ∈ l, x ≠ v → x ∈ l' := by
    intro v l
    induction l with
    | nil => intro h; cases h
    | cons a t iht =>
      intro hm
      by_cases hav : a = v
      · subst hav
        exact ⟨t, by simp, fun x hx hne => by
          rcases List.mem_cons.mp hx with rfl | ht
          · exact absurd rfl hne
          · exact ht⟩
      · rcases List.mem_cons.mp hm with rfl | ht
        · exact absurd rfl hav
        · obtain ⟨t', hlen, hsub⟩ := iht ht
          refine ⟨a :: t', by simp; omega, fun x hx hne => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hsub x hxt hne)
  induction hM generalizing C with
  | nil => exact Nat.zero_le _
  | @cons e M _ _ hdisj _ ih =>
    have hhit := hC e List.mem_cons_self
    rcases hhit with h1 | h2
    · obtain ⟨C', hlen, hsub⟩ := remove_one e.1 C h1
      have hC' : IsVertexCover M C' := by
        intro e' he'
        have hd := hdisj e' he'
        rcases hC e' (List.mem_cons_of_mem e he') with hc1 | hc2
        · exact Or.inl (hsub e'.1 hc1 (Ne.symm hd.1))
        · exact Or.inr (hsub e'.2 hc2 (Ne.symm hd.2.1))
      have hrec := ih C' hC'
      simp; omega
    · obtain ⟨C', hlen, hsub⟩ := remove_one e.2 C h2
      have hC' : IsVertexCover M C' := by
        intro e' he'
        have hd := hdisj e' he'
        rcases hC e' (List.mem_cons_of_mem e he') with hc1 | hc2
        · exact Or.inl (hsub e'.1 hc1 (Ne.symm hd.2.2.1))
        · exact Or.inr (hsub e'.2 hc2 (Ne.symm hd.2.2.2))
      have hrec := ih C' hC'
      simp; omega

theorem matching_sub_edges {V : Type} {E M : List (V × V)} (hM : IsMatching E M) :
    ∀ e ∈ M, e ∈ E := by
  induction hM with
  | nil => intro _ h; cases h
  | cons he _ _ _ ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | hm
    · exact he
    · exact ih e' hm

/-- **Vertex Cover 2-Approximation Theorem**:
    If `M` is a maximal matching of `E` (every edge in `E` shares an endpoint with `M`),
    then `matchingVertices M` is a vertex cover of `E` whose size is at most `2 * |C*|`
    for every optimal vertex cover `C*`. -/
theorem vertex_cover_two_approx {V : Type} [DecidableEq V] (E M : List (V × V))
    (hM : IsMatching E M)
    (hmax : ∀ e ∈ E, e.1 ∈ matchingVertices M ∨ e.2 ∈ matchingVertices M)
    (Copt : List V) (hopt : IsVertexCover E Copt) :
    IsVertexCover E (matchingVertices M) ∧
    (matchingVertices M).length ≤ 2 * Copt.length := by
  refine ⟨hmax, ?_⟩
  rw [matchingVertices_length]
  have hcovM : IsVertexCover M Copt := fun e he => hopt e (matching_sub_edges hM e he)
  have hle := matching_le_cover_of_matching hM Copt hcovM
  omega

/-! ### 2. Max-Cut 1/2-Approximation via Local Optimality -/

/-- Cut size of partition `cut : Fin n → Bool` on unweighted simple edges `E`. -/
def cutSize {n : Nat} (E : List (Fin n × Fin n)) (cut : Fin n → Bool) : Nat :=
  E.foldl (fun acc e => if cut e.1 != cut e.2 then acc + 1 else acc) 0

/-- Number of edges incident to `v` that are currently cut vs. uncut. -/
def incidentCut {n : Nat} (E : List (Fin n × Fin n)) (cut : Fin n → Bool) (v : Fin n) : Nat :=
  E.foldl (fun acc e => if (e.1 = v ∨ e.2 = v) ∧ (cut e.1 != cut e.2) then acc + 1 else acc) 0

def incidentUncut {n : Nat} (E : List (Fin n × Fin n)) (cut : Fin n → Bool) (v : Fin n) : Nat :=
  E.foldl (fun acc e => if (e.1 = v ∨ e.2 = v) ∧ (cut e.1 == cut e.2) then acc + 1 else acc) 0

def finSum {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

theorem foldl_sum_add {Alpha : Type} (l : List Alpha) (f g : Alpha → Nat) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  have shift : ∀ (m : List Alpha) (h : Alpha → Nat) (a : Nat),
      m.foldl (fun acc x => acc + h x) a = a + m.foldl (fun acc x => acc + h x) 0 := by
    intro m h
    induction m with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + h x), ih (h x), Nat.add_assoc]
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [shift xs (fun y => f y + g y), shift xs f, shift xs g, ih]; omega

/-- **Max-Cut 1/2-Approximation Core**:
    If a cut on a loopless graph satisfies `incidentUncut v ≤ incidentCut v` for every
    vertex `v` (i.e., flipping no single vertex improves the cut), then `2 * cutSize ≥ |E|`. -/
theorem max_cut_half_approx {n : Nat} (E : List (Fin n × Fin n)) (cut : Fin n → Bool)
    (hloopless : ∀ e ∈ E, e.1 ≠ e.2)
    (hlocal : ∀ v : Fin n, incidentUncut E cut v ≤ incidentCut E cut v) :
    E.length ≤ 2 * cutSize E cut := by
  have hshift : ∀ {Alpha : Type} (l : List Alpha) (f : Alpha → Nat) (a : Nat),
      l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
    intro Alpha l f
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + f x), ih (f x), Nat.add_assoc]
  have hfin_two : ∀ (u w : Fin n), u ≠ w →
      finSum (fun v : Fin n => if u = v ∨ w = v then 1 else 0) = 2 := by
    intro u w hne
    unfold finSum
    have aux : ∀ (l : List (Fin n)), l.Nodup →
        l.foldl (fun acc v => acc + if u = v ∨ w = v then 1 else 0) 0 =
        (if u ∈ l then 1 else 0) + (if w ∈ l then 1 else 0) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, Nat.zero_add]
        rw [hshift t, ih hnd.2]
        by_cases hau : u = a
        · subst hau
          have haw : w ≠ u := Ne.symm hne
          simp [haw, hnd.1]
        · by_cases haw : w = a
          · subst haw
            simp [hau, hnd.1]; omega
          · simp [hau, haw]
    rw [aux (List.finRange n) (List.nodup_finRange n)]
    simp [List.mem_finRange]
  -- Summing `incidentCut` over all `v` equals `2 * cutSize`, and summing `incidentUncut` equals `2 * (|E| - cutSize)`.
  have hdouble : ∀ (P : Fin n × Fin n → Bool),
      finSum (fun v => E.foldl (fun acc e => if (e.1 = v ∨ e.2 = v) ∧ P e then acc + 1 else acc) 0) =
      2 * E.foldl (fun acc e => if P e then acc + 1 else acc) 0 := by
    intro P
    -- Induction on `E`
    have auxE : ∀ (es : List (Fin n × Fin n)), (∀ e ∈ es, e.1 ≠ e.2) →
        finSum (fun v => es.foldl (fun acc e => acc + if (e.1 = v ∨ e.2 = v) ∧ P e then 1 else 0) 0) =
        2 * es.foldl (fun acc e => acc + if P e then 1 else 0) 0 := by
      intro es
      induction es with
      | nil =>
        intro _; simp only [List.foldl_nil, Nat.mul_zero]
        unfold finSum
        have h0 : ∀ (l : List (Fin n)), l.foldl (fun acc _ => acc + 0) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ t ih => simp only [List.foldl_cons, Nat.zero_add]; exact ih
        exact h0 _
      | cons e rest ih =>
        intro hll
        have hne := hll e List.mem_cons_self
        have hrec := ih (fun e' he' => hll e' (List.mem_cons_of_mem e he'))
        have hstep1 : (fun v => (e :: rest).foldl (fun acc x => acc + if (x.1 = v ∨ x.2 = v) ∧ P x then 1 else 0) 0) =
            (fun v => (if (e.1 = v ∨ e.2 = v) ∧ P e then 1 else 0) +
              rest.foldl (fun acc x => acc + if (x.1 = v ∨ x.2 = v) ∧ P x then 1 else 0) 0) := by
          funext v; simp only [List.foldl_cons, Nat.zero_add]; exact hshift rest _ _
        have hfin_add : ∀ f g : Fin n → Nat, finSum (fun v => f v + g v) = finSum f + finSum g :=
          fun f g => foldl_sum_add (List.finRange n) f g
        rw [hstep1, hfin_add, hrec]
        have hstep2 : (e :: rest).foldl (fun acc x => acc + if P x then 1 else 0) 0 =
            (if P e then 1 else 0) + rest.foldl (fun acc x => acc + if P x then 1 else 0) 0 := by
          simp only [List.foldl_cons, Nat.zero_add]; exact hshift rest _ _
        rw [hstep2, Nat.mul_add]
        cases hPe : P e
        · simp only [Bool.false_eq_true, and_false, ↓reduceIte, Nat.mul_zero]
          have h0 : finSum (fun _ : Fin n => 0) = 0 := by
            unfold finSum
            have aux0 : ∀ (l : List (Fin n)), l.foldl (fun acc _ => acc + 0) 0 = 0 := by
              intro l; induction l with | nil => rfl | cons _ t ih => simp only [List.foldl_cons, Nat.zero_add]; exact ih
            exact aux0 _
          rw [h0]
        · simp only [and_true, ↓reduceIte, Nat.mul_one]
          rw [hfin_two e.1 e.2 hne]
    have hrew1 : ∀ (v : Fin n),
        E.foldl (fun acc e => if (e.1 = v ∨ e.2 = v) ∧ P e then acc + 1 else acc) 0 =
        E.foldl (fun acc e => acc + if (e.1 = v ∨ e.2 = v) ∧ P e then 1 else 0) 0 := by
      intro v; congr 1; funext acc e; split <;> simp
    have hrew2 : E.foldl (fun acc e => if P e then acc + 1 else acc) 0 =
        E.foldl (fun acc e => acc + if P e then 1 else 0) 0 := by
      congr 1; funext acc e; split <;> simp
    simp only [hrew1, hrew2]
    exact auxE E hloopless
  have hsum_le : finSum (incidentUncut E cut) ≤ finSum (incidentCut E cut) := by
    unfold finSum
    have aux : ∀ (l : List (Fin n)) (a b : Nat), a ≤ b →
        l.foldl (fun acc v => acc + incidentUncut E cut v) a ≤
        l.foldl (fun acc v => acc + incidentCut E cut v) b := by
      intro l; induction l with
      | nil => intro _ _ hab; exact hab
      | cons v t ih =>
        intro a b hab; simp only [List.foldl_cons]
        apply ih; have := hlocal v; omega
    exact aux _ 0 0 (Nat.le_refl 0)
  have hcut2 := hdouble (fun e => cut e.1 != cut e.2)
  have huncut2 := hdouble (fun e => cut e.1 == cut e.2)
  have hpart : E.foldl (fun acc e => if (cut e.1 != cut e.2) then acc + 1 else acc) 0 +
      E.foldl (fun acc e => if (cut e.1 == cut e.2) then acc + 1 else acc) 0 = E.length := by
    have aux : ∀ (es : List (Fin n × Fin n)) (a b : Nat),
        es.foldl (fun acc e => if (cut e.1 != cut e.2) then acc + 1 else acc) a +
        es.foldl (fun acc e => if (cut e.1 == cut e.2) then acc + 1 else acc) b = a + b + es.length := by
      intro es; induction es with
      | nil => intro a b; simp
      | cons e rest ih =>
        intro a b; simp only [List.foldl_cons, List.length_cons]
        match cut e.1, cut e.2 with
        | false, false => simp only [bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rw [ih]; omega
        | true, true => simp only [bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rw [ih]; omega
        | false, true => simp only [show (false != true) = true from rfl, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [ih]; omega
        | true, false => simp only [show (true != false) = true from rfl, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [ih]; omega
    simpa using aux E 0 0
  unfold cutSize incidentCut incidentUncut at *
  omega

/-! ### 3. Gap-Preserving Reductions & Hardness of Approximation -/

/-- A promise gap problem `(Yes, No)` on instance type `X` with disjoint YES/NO sets. -/
structure PromiseProblem (X : Type) where
  Yes : X → Prop
  No  : X → Prop
  disj : ∀ x, ¬ (Yes x ∧ No x)

/-- A gap-preserving reduction from promise problem `Π` to a maximization problem
    with optimal value `opt : Y → Nat` and gap parameters `s < c` (scaled integers). -/
structure GapReduction {X Y : Type} (Prob : PromiseProblem X) (opt : Y → Nat) (c s : Nat) where
  reduce : X → Y
  yes_ge : ∀ x, Prob.Yes x → c ≤ opt (reduce x)
  no_le  : ∀ x, Prob.No x → opt (reduce x) ≤ s

/-- **Gap-Preserving Reduction Hardness**:
    If `alg : Y → Nat` is an approximation algorithm satisfying `alg y ≤ opt y` and
    `num * opt y ≤ den * alg y` (a `num/den`-approximation) where `den * s < num * c`,
    then thresholding `alg (R.reduce x)` strictly separates `Prob.Yes` from `Prob.No`. -/
theorem gap_reduction_decides_promise {X Y : Type} {Prob : PromiseProblem X}
    {opt : Y → Nat} {c s num den : Nat}
    (R : GapReduction Prob opt c s)
    (alg : Y → Nat)
    (hvalid : ∀ y, alg y ≤ opt y)
    (happrox : ∀ y, num * opt y ≤ den * alg y)
    (hgap : den * s < num * c) :
    ∃ dec : X → Bool,
      (∀ x, Prob.Yes x → dec x = true) ∧
      (∀ x, Prob.No x → dec x = false) := by
  refine ⟨fun x => decide (num * c ≤ den * alg (R.reduce x)), ?_, ?_⟩
  · intro x hyes
    rw [decide_eq_true_eq]
    have h1 := R.yes_ge x hyes
    have h2 := happrox (R.reduce x)
    have h3 : num * c ≤ num * opt (R.reduce x) := Nat.mul_le_mul_left num h1
    omega
  · intro x hno
    rw [decide_eq_false_iff_not]
    have h1 := R.no_le x hno
    have h2 := hvalid (R.reduce x)
    have h3 : den * alg (R.reduce x) ≤ den * s := Nat.mul_le_mul_left den (Nat.le_trans h2 h1)
    omega

#print axioms vertex_cover_two_approx
#print axioms max_cut_half_approx
#print axioms gap_reduction_decides_promise

end ComplexityTheory.ApproximationAndGaps
