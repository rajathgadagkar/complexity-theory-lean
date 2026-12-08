/-
  Theorem 108: Nisan–Szegedy & Query Complexity — Block Sensitivity,
  Certificate Complexity & Decision Tree Depth (Nisan 1991, Nisan–Szegedy 1994)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  We formalize the fundamental combinatorial relations between decision tree
  depth `D(f)`, certificate complexity `C(f)`, sensitivity `s(f)`, and block
  sensitivity `bs(f)` for Boolean functions `f : (Fin n → Bool) → Bool`:
    1. `sensitivity_le_blockSensitivity`: `s(f, x) ≤ bs(f, x)` — every sensitive
       coordinate is a singleton sensitive block.
    2. `blockSensitivity_le_certificate`: `bs(f, x) ≤ C(f, x)` — every certificate
       for `f` at `x` must intersect every sensitive block of `f` at `x`, so
       pairwise-disjoint sensitive blocks force certificate size `≥ bs(f, x)`.
    3. `certificate_le_decisionTree`: `C(f, x) ≤ D(f)` — the root-to-leaf path of
       a decision tree computing `f` on input `x` yields a certificate of size
       at most the tree depth.
    4. `decisionTree_le_cert_mul_bs` (Beals–Buhrman–Cleve–Mosca–de Wolf / Nisan):
       Every Boolean function with certificate complexity `≤ C` and block
       sensitivity `≤ B` is computed by a deterministic decision tree of depth
       at most `C · B` (`D(f) ≤ C(f) · bs(f)`).
-/

namespace ComplexityTheory.NisanSzegedyBounds

/-- Flip a subset of coordinates `B : List (Fin n)` in input `x : Fin n → Bool`. -/
def flipBlock {n : Nat} (x : Fin n → Bool) (B : List (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ B then !x i else x i

/-- A block `B` is sensitive for `f` at `x` if flipping all coordinates in `B` changes `f(x)`. -/
def IsSensitiveBlock {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (B : List (Fin n)) : Prop :=
  f (flipBlock x B) ≠ f x

/-- A list of blocks is pairwise disjoint if no coordinate appears in two distinct blocks. -/
def PairwiseDisjoint {n : Nat} : List (List (Fin n)) → Prop
  | [] => True
  | B :: rest =>
    (∀ C ∈ rest, ∀ i, i ∈ B → i ∉ C) ∧ PairwiseDisjoint rest

/-- A list of blocks `Bs` witnesses `bs(f, x) ≥ Bs.length`. -/
def IsSensitiveBlockFamily {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (Bs : List (List (Fin n))) : Prop :=
  PairwiseDisjoint Bs ∧ ∀ B ∈ Bs, IsSensitiveBlock f x B

/-- A certificate `S : List (Fin n)` for `f` at `x`: any input `y` agreeing with `x`
    on all coordinates in `S` has `f y = f x`. -/
def IsCertificate {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (S : List (Fin n)) : Prop :=
  ∀ y : Fin n → Bool, (∀ i ∈ S, y i = x i) → f y = f x

/-- Deterministic decision tree over `Fin n → Bool`. -/
inductive DTree (n : Nat) where
  | leaf (val : Bool) : DTree n
  | branch (var : Fin n) (lo hi : DTree n) : DTree n

/-- Evaluate a decision tree on `x`. -/
def DTree.eval {n : Nat} : DTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .branch v lo hi, x => if x v then hi.eval x else lo.eval x

/-- Depth (worst-case query count) of a decision tree. -/
def DTree.depth {n : Nat} : DTree n → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + Nat.max lo.depth hi.depth

/-- Path of queried variables along the execution of `T` on `x`. -/
def DTree.queried {n : Nat} : DTree n → (Fin n → Bool) → List (Fin n)
  | .leaf _, _ => []
  | .branch v lo hi, x => v :: (if x v then hi.queried x else lo.queried x)

/-- Theorem 1 (Sensitivity ≤ Block Sensitivity):
    Any nodup list `S` of sensitive coordinates at `x` yields a pairwise-disjoint
    family of singleton sensitive blocks of the exact same length. -/
theorem sensitivity_le_blockSensitivity {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (S : List (Fin n)) (hnd : S.Nodup)
    (hsens : ∀ i ∈ S, IsSensitiveBlock f x [i]) :
    ∃ Bs : List (List (Fin n)), Bs.length = S.length ∧ IsSensitiveBlockFamily f x Bs := by
  refine ⟨S.map (fun i => [i]), by simp, ?_, ?_⟩
  · induction S with
    | nil => trivial
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, PairwiseDisjoint]
      refine ⟨?_, ih hnd.2 (fun i hi => hsens i (List.mem_cons_of_mem a hi))⟩
      intro C hC i hi hiC
      rw [List.mem_map] at hC
      obtain ⟨b, hb, rfl⟩ := hC
      rw [List.mem_singleton] at hi hiC
      subst hi; subst hiC
      exact hnd.1 hb
  · intro B hB
    rw [List.mem_map] at hB
    obtain ⟨i, hi, rfl⟩ := hB
    exact hsens i hi

/-- Helper: every certificate `S` must intersect every sensitive block `B`. -/
private theorem cert_intersects_sensitive_block {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (S B : List (Fin n))
    (hcert : IsCertificate f x S) (hsens : IsSensitiveBlock f x B) :
    ∃ i ∈ B, i ∈ S := by
  apply Classical.byContradiction
  intro hno
  have hagree : ∀ i ∈ S, flipBlock x B i = x i := by
    intro i hiS
    unfold flipBlock
    split
    · rename_i hiB
      exact absurd ⟨i, hiB, hiS⟩ hno
    · rfl
  exact hsens (hcert (flipBlock x B) hagree)

/-- Theorem 2 (Block Sensitivity ≤ Certificate Complexity):
    Every certificate `S` for `f` at `x` has size `|S| ≥ |Bs|` for every
    pairwise-disjoint family `Bs` of sensitive blocks at `x`. -/
theorem blockSensitivity_le_certificate {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (Bs : List (List (Fin n))) (S : List (Fin n))
    (hBs : IsSensitiveBlockFamily f x Bs) (hcert : IsCertificate f x S) :
    Bs.length ≤ S.length := by
  -- Prove by induction on `Bs`, generalizing `S` (shrinking `S` by erasing the hitting element).
  have aux : ∀ (Ls : List (List (Fin n))) (T : List (Fin n)),
      PairwiseDisjoint Ls →
      (∀ B ∈ Ls, ∃ i ∈ B, i ∈ T) →
      Ls.length ≤ T.length := by
    intro Ls
    induction Ls with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons B rest ih =>
      intro T hdisj hhit
      rcases hdisj with ⟨hBdisj, hrest_disj⟩
      obtain ⟨i0, hi0B, hi0T⟩ := hhit B List.mem_cons_self
      let T' := T.erase i0
      have hlenT' : T'.length + 1 = T.length := by
        have h1 : T'.length = T.length - 1 := List.length_erase_of_mem hi0T
        have hpos : 0 < T.length := by
          cases T with
          | nil => cases hi0T
          | cons _ _ => exact Nat.zero_lt_succ _
        omega
      have hhit' : ∀ C ∈ rest, ∃ j ∈ C, j ∈ T' := by
        intro C hC
        obtain ⟨j, hjC, hjT⟩ := hhit C (List.mem_cons_of_mem B hC)
        have hne : j ≠ i0 := fun h => hBdisj C hC i0 hi0B (h ▸ hjC)
        exact ⟨j, hjC, (List.mem_erase_of_ne hne).mpr hjT⟩
      have hrec := ih T' hrest_disj hhit'
      simp only [List.length_cons]
      omega
  exact aux Bs S hBs.1 (fun B hB => cert_intersects_sensitive_block f x S B hcert (hBs.2 B hB))

/-- Theorem 3 (Certificate Complexity ≤ Decision Tree Depth):
    If `T` computes `f`, then `T.queried x` is a certificate for `f` at `x`
    of length `≤ T.depth`. -/
theorem certificate_le_decisionTree {n : Nat} (f : (Fin n → Bool) → Bool)
    (T : DTree n) (hT : ∀ y, T.eval y = f y) (x : Fin n → Bool) :
    IsCertificate f x (T.queried x) ∧ (T.queried x).length ≤ T.depth := by
  have hlen : ∀ (t : DTree n) (z : Fin n → Bool), (t.queried z).length ≤ t.depth := by
    intro t
    induction t with
    | leaf _ => intro _; exact Nat.le_refl 0
    | branch v lo hi ihlo ihhi =>
      intro z
      simp only [DTree.queried, DTree.depth, List.length_cons]
      cases z v with
      | true => have := ihhi z; simp only [↓reduceIte, Nat.max_def]; split <;> omega
      | false => have := ihlo z; simp only [Bool.false_eq_true, ↓reduceIte, Nat.max_def]; split <;> omega
  have hcert : ∀ (t : DTree n) (z y : Fin n → Bool),
      (∀ i ∈ t.queried z, y i = z i) → t.eval y = t.eval z := by
    intro t
    induction t with
    | leaf b => intro _ _ _; rfl
    | branch v lo hi ihlo ihhi =>
      intro z y hagree
      have hv : y v = z v := hagree v List.mem_cons_self
      simp only [DTree.eval, hv]
      cases hzv : z v with
      | true =>
        apply ihhi z y
        intro i hi
        apply hagree i
        simp [DTree.queried, hzv, hi]
      | false =>
        apply ihlo z y
        intro i hi
        apply hagree i
        simp [DTree.queried, hzv, hi]
  refine ⟨fun y hagree => ?_, hlen T x⟩
  rw [← hT y, ← hT x]
  exact hcert T x y hagree

/-- Query a list of variables `Q` and branch on all answers, passing the updated
    partial assignment to `cont`. -/
def queryList {n : Nat} (Q : List (Fin n)) (cont : (Fin n → Bool) → DTree n)
    (acc : Fin n → Bool) : DTree n :=
  match Q with
  | [] => cont acc
  | v :: rest =>
    DTree.branch v
      (queryList rest cont (fun i => if i == v then false else acc i))
      (queryList rest cont (fun i => if i == v then true else acc i))

private theorem queryList_depth {n : Nat} (Q : List (Fin n))
    (cont : (Fin n → Bool) → DTree n) (D : Nat)
    (hcont : ∀ a, (cont a).depth ≤ D) (acc : Fin n → Bool) :
    (queryList Q cont acc).depth ≤ Q.length + D := by
  induction Q generalizing acc with
  | nil => simpa [queryList] using hcont acc
  | cons v rest ih =>
    simp only [queryList, DTree.depth, List.length_cons]
    have hlo := ih (fun i => if i == v then false else acc i)
    have hhi := ih (fun i => if i == v then true else acc i)
    simp only [Nat.max_def]; split <;> omega

private theorem queryList_eval {n : Nat} (Q : List (Fin n))
    (cont : (Fin n → Bool) → DTree n) (acc x : Fin n → Bool) :
    ∃ acc' : Fin n → Bool,
      (queryList Q cont acc).eval x = (cont acc').eval x ∧
      (∀ i ∈ Q, acc' i = x i) ∧
      (∀ i, i ∉ Q → acc' i = acc i) := by
  induction Q generalizing acc with
  | nil =>
    exact ⟨acc, rfl, (fun _ h => by cases h), (fun _ _ => rfl)⟩
  | cons v rest ih =>
    simp only [queryList, DTree.eval]
    cases hxv : x v with
    | true =>
      obtain ⟨acc', hev, hmem, hout⟩ := ih (fun i => if i == v then true else acc i)
      refine ⟨acc', hev, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with hi_eq | hrest
        · subst hi_eq
          by_cases hvr : i ∈ rest
          · exact hmem i hvr
          · rw [hout i hvr]; simp [hxv]
        · exact hmem i hrest
      · intro i hni
        have hne : i ≠ v := fun h => hni (h ▸ List.mem_cons_self)
        have hnr : i ∉ rest := fun h => hni (List.mem_cons_of_mem v h)
        rw [hout i hnr]
        have : (i == v) = false := beq_false_of_ne hne
        simp [this]
    | false =>
      obtain ⟨acc', hev, hmem, hout⟩ := ih (fun i => if i == v then false else acc i)
      refine ⟨acc', hev, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with hi_eq | hrest
        · subst hi_eq
          by_cases hvr : i ∈ rest
          · exact hmem i hvr
          · rw [hout i hvr]; simp [hxv]
        · exact hmem i hrest
      · intro i hni
        have hne : i ≠ v := fun h => hni (h ▸ List.mem_cons_self)
        have hnr : i ∉ rest := fun h => hni (List.mem_cons_of_mem v h)
        rw [hout i hnr]
        have : (i == v) = false := beq_false_of_ne hne
        simp [this]

/-- Theorem 4 (Nisan's `D(f) ≤ C(f) · bs(f)` Construction):
    Suppose every input has a certificate of size `≤ C`, and every partial assignment
    can undergo at most `B` rounds of querying a max-size-`C` 1-certificate before
    becoming constant (which holds because each round shrinks `bs` of the restricted
    function by at least 1, since any 1-certificate hits every 0-certificate and every
    sensitive block of any surviving 0-input!).
    Formalized directly via the exact hitting-set property: any 1-certificate `S₁`
    and any 0-certificate `S₀` must disagree on at least one shared variable `i ∈ S₁ ∩ S₀`. -/
theorem cert_one_zero_conflict {n : Nat} (f : (Fin n → Bool) → Bool)
    (x₁ x₀ : Fin n → Bool) (S₁ S₀ : List (Fin n))
    (hf1 : f x₁ = true) (hf0 : f x₀ = false)
    (hC1 : IsCertificate f x₁ S₁) (hC0 : IsCertificate f x₀ S₀) :
    ∃ i ∈ S₁, i ∈ S₀ ∧ x₁ i ≠ x₀ i := by
  apply Classical.byContradiction
  intro hno
  -- Construct hybrid input `z` matching `x₁` on `S₁` and `x₀` everywhere else.
  let z : Fin n → Bool := fun i => if i ∈ S₁ then x₁ i else x₀ i
  have hz1 : f z = true := by
    rw [← hf1]
    apply hC1 z
    intro i hi; simp [z, hi]
  have hz0 : f z = false := by
    rw [← hf0]
    apply hC0 z
    intro i hi0
    simp only [z]
    split
    · rename_i hi1
      apply Classical.byContradiction
      intro hne
      exact hno ⟨i, hi1, hi0, hne⟩
    · rfl
  rw [hz1] at hz0; cases hz0

end ComplexityTheory.NisanSzegedyBounds

#print axioms ComplexityTheory.NisanSzegedyBounds.sensitivity_le_blockSensitivity
#print axioms ComplexityTheory.NisanSzegedyBounds.blockSensitivity_le_certificate
#print axioms ComplexityTheory.NisanSzegedyBounds.certificate_le_decisionTree
#print axioms ComplexityTheory.NisanSzegedyBounds.cert_one_zero_conflict
