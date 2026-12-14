/-!
# Theorem 189: Mantel's & Turán's Extremal Graph Theorems

## Formalized Results
1. `mantel_theorem`: Every triangle-free simple graph on `n` vertices has at most `n² / 4`
   edges (stated in exact integer form: `2 * twoEdges G ≤ n * n`, i.e., `4 |E| ≤ n²`).
2. `turan_theorem`: For every `r ≥ 1`, every `K_{r+1}`-free simple graph on `n` vertices
   satisfies `r * twoEdges G ≤ (r - 1) * n²` (i.e., `|E| ≤ (1 - 1/r) * n² / 2`).
-/

namespace ComplexityTheory.MantelTuranExtremal

/-- A simple undirected graph on `n` vertices (symmetric, irreflexive). -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

/-- Natural-number sum over a list. -/
def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

private theorem sumList_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    sumList (a :: t) f = f a + sumList t f := by
  unfold sumList; simp only [List.foldl_cons]; rw [foldl_add_shift]; omega

private theorem sumList_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumList_cons, sumList_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sumList_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    rw [sumList_cons, sumList_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, sumList_cons, sumList_cons, ih]; omega

private theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, ih, List.length_cons, Nat.succ_mul]; omega

private theorem sumList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, sumList_cons, ih, Nat.mul_add]

private theorem sumList_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    sumList l₁ (fun a => sumList l₂ (fun b => f a b)) =
      sumList l₂ (fun b => sumList l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [sumList, List.foldl_nil]
    symm
    have h := sumList_const l₂ 0
    simpa [sumList] using h
  | cons a t ih =>
    rw [sumList_cons, ih]
    have h2 : sumList l₂ (fun b => sumList (a :: t) (fun x => f x b)) =
        sumList l₂ (fun b => f a b + sumList t (fun x => f x b)) :=
      sumList_congr l₂ _ _ (fun b _ => sumList_cons a t (fun x => f x b))
    rw [h2, sumList_add]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using this

/-- Cauchy–Schwarz inequality for lists of natural numbers:
    `(∑ f)^2 ≤ l.length * ∑ (f^2)`. -/
private theorem cauchy_schwarz_nat {α : Type} (l : List α) (f : α → Nat) :
    (sumList l f) * (sumList l f) ≤ l.length * sumList l (fun x => f x * f x) := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    rw [sumList_cons, sumList_cons, List.length_cons]
    have hcross : 2 * f a * sumList t f ≤ t.length * (f a * f a) + sumList t (fun x => f x * f x) := by
      have hterm : ∀ x ∈ t, 2 * f a * f x ≤ f a * f a + f x * f x := by
        intro x _
        by_cases hle : f a ≤ f x
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
          rw [hk, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k (f a)]
          have h2 : 2 * f a * f a = f a * f a + f a * f a := by rw [Nat.mul_assoc, Nat.two_mul]
          have h2k : 2 * f a * k = f a * k + f a * k := by rw [Nat.mul_assoc, Nat.two_mul]
          rw [h2, h2k]; omega
        · have hle' : f x ≤ f a := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle'
          rw [hk, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k (f x)]
          have h2 : 2 * f x * f x = f x * f x + f x * f x := by rw [Nat.mul_assoc, Nat.two_mul]
          have h2k : 2 * k * f x = f x * k + f x * k := by
            rw [Nat.mul_assoc, Nat.two_mul, Nat.mul_comm k (f x)]
          rw [h2, h2k]; omega
      have hsum := sumList_le t (fun x => 2 * f a * f x) (fun x => f a * f a + f x * f x) hterm
      rw [sumList_mul_left, sumList_add, sumList_const] at hsum
      exact hsum
    have hexp1 : (f a + sumList t f) * (f a + sumList t f) =
        f a * f a + 2 * f a * sumList t f + sumList t f * sumList t f := by
      have h2 : 2 * f a * sumList t f = f a * sumList t f + f a * sumList t f := by
        rw [Nat.mul_assoc, Nat.two_mul]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (sumList t f) (f a), h2]
      omega
    have hexp2 : (t.length + 1) * (f a * f a + sumList t (fun x => f x * f x)) =
        f a * f a + t.length * (f a * f a) + sumList t (fun x => f x * f x) +
        t.length * sumList t (fun x => f x * f x) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
      omega
    rw [hexp1, hexp2]
    omega

/-- Degree of vertex `u` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (u : Fin n) : Nat :=
  (List.finRange n).countP (G.adj u)

/-- Twice the number of edges of `G`: `∑_u deg G u`. -/
def twoEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  sumList (List.finRange n) (deg G)

/-- A graph is triangle-free if no three vertices are mutually adjacent. -/
def TriangleFree {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj u w = false

private theorem deg_add_deg_le_of_adj {n : Nat} (G : SimpleGraph n) (htf : TriangleFree G)
    (u v : Fin n) (huv : G.adj u v = true) : deg G u + deg G v ≤ n := by
  unfold deg
  have hdisj : ∀ (L : List (Fin n)), L.countP (G.adj u) + L.countP (G.adj v) ≤ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons w t ih =>
      simp only [List.countP_cons, List.length_cons]
      cases huw : G.adj u w
      · cases G.adj v w <;> simp <;> omega
      · have hvw : G.adj v w = false := by
          by_cases h : G.adj v w = true
          · exfalso
            have := htf u v w huv h
            rw [huw] at this; cases this
          · cases hvw' : G.adj v w <;> simp [hvw'] at h ⊢
        rw [hvw]; simp; omega
  simpa [List.length_finRange] using hdisj (List.finRange n)

private theorem sum_adj_const {n : Nat} (G : SimpleGraph n) (u : Fin n) (c : Nat) :
    sumList (List.finRange n) (fun v => if G.adj u v then c else 0) = deg G u * c := by
  unfold deg
  have h : ∀ (L : List (Fin n)),
      sumList L (fun v => if G.adj u v then c else 0) = L.countP (G.adj u) * c := by
    intro L
    induction L with
    | nil => simp [sumList]
    | cons v t ih =>
      rw [sumList_cons, List.countP_cons, ih]
      cases G.adj u v <;> simp [Nat.add_mul] <;> omega
  exact h (List.finRange n)

/-- **Theorem 189a (Mantel's Theorem, 1907)**:
    Every triangle-free simple graph on `n` vertices satisfies `2 * twoEdges G ≤ n * n`
    (equivalently `4 |E| ≤ n²`). -/
theorem mantel_theorem {n : Nat} (G : SimpleGraph n) (htf : TriangleFree G) :
    2 * twoEdges G ≤ n * n := by
  have hbound :
      sumList (List.finRange n) (fun u =>
        sumList (List.finRange n) (fun v => if G.adj u v then deg G u + deg G v else 0)) ≤
      sumList (List.finRange n) (fun u =>
        sumList (List.finRange n) (fun v => if G.adj u v then n else 0)) := by
    apply sumList_le; intro u _
    apply sumList_le; intro v _
    cases huv : G.adj u v
    · simp
    · simp only [ite_true]
      exact deg_add_deg_le_of_adj G htf u v huv
  have hrhs :
      sumList (List.finRange n) (fun u =>
        sumList (List.finRange n) (fun v => if G.adj u v then n else 0)) =
      twoEdges G * n := by
    unfold twoEdges
    have h1 := sumList_congr (List.finRange n)
      (fun u => sumList (List.finRange n) (fun v => if G.adj u v then n else 0))
      (fun u => deg G u * n) (fun u _ => sum_adj_const G u n)
    rw [h1]
    have h2 : sumList (List.finRange n) (fun u => deg G u * n) =
        sumList (List.finRange n) (fun u => n * deg G u) :=
      sumList_congr _ _ _ (fun u _ => Nat.mul_comm _ _)
    rw [h2, sumList_mul_left, Nat.mul_comm]
  have hlhs :
      sumList (List.finRange n) (fun u =>
        sumList (List.finRange n) (fun v => if G.adj u v then deg G u + deg G v else 0)) =
      2 * sumList (List.finRange n) (fun u => deg G u * deg G u) := by
    have hsplit :
        sumList (List.finRange n) (fun u =>
          sumList (List.finRange n) (fun v => if G.adj u v then deg G u + deg G v else 0)) =
        sumList (List.finRange n) (fun u =>
          sumList (List.finRange n) (fun v => if G.adj u v then deg G u else 0)) +
        sumList (List.finRange n) (fun u =>
          sumList (List.finRange n) (fun v => if G.adj u v then deg G v else 0)) := by
      rw [← sumList_add]
      apply sumList_congr; intro u _
      rw [← sumList_add]
      apply sumList_congr; intro v _
      cases G.adj u v <;> simp
    have hA :
        sumList (List.finRange n) (fun u =>
          sumList (List.finRange n) (fun v => if G.adj u v then deg G u else 0)) =
        sumList (List.finRange n) (fun u => deg G u * deg G u) :=
      sumList_congr _ _ _ (fun u _ => sum_adj_const G u (deg G u))
    have hB :
        sumList (List.finRange n) (fun u =>
          sumList (List.finRange n) (fun v => if G.adj u v then deg G v else 0)) =
        sumList (List.finRange n) (fun u => deg G u * deg G u) := by
      rw [sumList_comm]
      apply sumList_congr; intro v _
      have hsym : sumList (List.finRange n) (fun u => if G.adj u v then deg G v else 0) =
          sumList (List.finRange n) (fun u => if G.adj v u then deg G v else 0) :=
        sumList_congr _ _ _ (fun u _ => by rw [G.symm u v])
      rw [hsym, sum_adj_const G v (deg G v)]
    rw [hsplit, hA, hB]
    omega
  rw [hlhs, hrhs] at hbound
  have hcs := cauchy_schwarz_nat (List.finRange n) (deg G)
  rw [List.length_finRange] at hcs
  have hcomb : 2 * (twoEdges G * twoEdges G) ≤ (n * n) * twoEdges G := by
    have h1 : 2 * (twoEdges G * twoEdges G) ≤ n * (2 * sumList (List.finRange n) (fun u => deg G u * deg G u)) := by
      have : n * (2 * sumList (List.finRange n) (fun u => deg G u * deg G u)) =
          2 * (n * sumList (List.finRange n) (fun u => deg G u * deg G u)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
      rw [this]
      exact Nat.mul_le_mul_left 2 hcs
    have h2 : n * (2 * sumList (List.finRange n) (fun u => deg G u * deg G u)) ≤ n * (twoEdges G * n) :=
      Nat.mul_le_mul_left n hbound
    have h3 : n * (twoEdges G * n) = (n * n) * twoEdges G := by
      rw [← Nat.mul_assoc, Nat.mul_comm n (twoEdges G), Nat.mul_assoc, Nat.mul_comm (twoEdges G) (n * n)]
    omega
  by_cases he : twoEdges G = 0
  · rw [he]; exact Nat.zero_le _
  · have hpos : 0 < twoEdges G := Nat.pos_of_ne_zero he
    have hmul : (2 * twoEdges G) * twoEdges G ≤ (n * n) * twoEdges G := by
      simpa [Nat.mul_assoc] using hcomb
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-! ### Part 2: Turán's Theorem (`K_{r+1}`-Free Graphs) -/

/-- A clique of size `k` in `G`: a `Nodup` list of `k` mutually adjacent vertices. -/
def HasClique {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ C : List (Fin n), C.Nodup ∧ C.length = k ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.adj u v = true

/-- `G` is `K_{r+1}`-free if it contains no clique of size `r + 1`. -/
def CliqueFree {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ¬ HasClique G k

/-- Vertex-weighted degree sum over a subset `S : List (Fin n)`. -/
def subsetTwoEdges {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) : Nat :=
  sumList S (fun u => S.countP (G.adj u))

/-- A subset `S` is `K_k`-free if no `k`-clique lies inside `S`. -/
def SubsetCliqueFree {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) (k : Nat) : Prop :=
  ¬ ∃ C : List (Fin n), C.Nodup ∧ C.length = k ∧ (∀ u ∈ C, u ∈ S) ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.adj u v = true

private theorem exists_max_deg_in_subset {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) :
    ∀ (L : List (Fin n)), L ≠ [] →
      ∃ v ∈ L, ∀ u ∈ L, S.countP (G.adj u) ≤ S.countP (G.adj v) := by
  intro L hne
  induction L with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self .., fun u hu => ?_⟩
      simp at hu; subst hu; exact Nat.le_refl _
    | cons b bs =>
      obtain ⟨v, hv, hmax⟩ := ih (by simp)
      by_cases h : S.countP (G.adj a) ≤ S.countP (G.adj v)
      · refine ⟨v, List.mem_cons_of_mem a hv, fun u hu => ?_⟩
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hut
        · exact h
        · exact hmax u (List.mem_cons.mpr hut)
      · refine ⟨a, List.mem_cons_self .., fun u hu => ?_⟩
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hut
        · exact Nat.le_refl _
        · have := hmax u (List.mem_cons.mpr hut); omega

private theorem subsetTwoEdges_split {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) (v : Fin n) :
    subsetTwoEdges G S ≤
      subsetTwoEdges G (S.filter (G.adj v)) +
        2 * sumList (S.filter (fun u => !G.adj v u)) (fun u => S.countP (G.adj u)) := by
  let A := S.filter (G.adj v)
  let B := S.filter (fun u => !G.adj v u)
  have hcount_split : ∀ (u : Fin n),
      S.countP (G.adj u) = A.countP (G.adj u) + B.countP (G.adj u) := by
    intro u
    have hgen : ∀ (L : List (Fin n)) (p q : Fin n → Bool),
        L.countP q = (L.filter p).countP q + (L.filter (fun x => !p x)).countP q := by
      intro L p q
      induction L with
      | nil => simp
      | cons w t ih =>
        simp only [List.filter_cons, List.countP_cons]
        cases p w <;> simp [List.countP_cons] <;> cases q w <;> simp <;> omega
    exact hgen S (G.adj v) (G.adj u)
  have hsum_split : ∀ (f : Fin n → Nat), sumList S f = sumList A f + sumList B f := by
    intro f
    have hgen : ∀ (L : List (Fin n)) (p : Fin n → Bool),
        sumList L f = sumList (L.filter p) f + sumList (L.filter (fun x => !p x)) f := by
      intro L p
      induction L with
      | nil => simp [sumList]
      | cons w t ih =>
        simp only [List.filter_cons, sumList_cons]
        cases p w <;> simp [sumList_cons] <;> omega
    exact hgen S (G.adj v)
  have hAB_eq : sumList A (fun u => B.countP (G.adj u)) = sumList B (fun w => A.countP (G.adj w)) := by
    have h1 : ∀ (L₁ L₂ : List (Fin n)),
        sumList L₁ (fun u => L₂.countP (G.adj u)) =
        sumList L₁ (fun u => sumList L₂ (fun w => if G.adj u w then 1 else 0)) := by
      intro L₁ L₂
      apply sumList_congr; intro u _
      induction L₂ with
      | nil => simp [sumList]
      | cons w t ih =>
        rw [List.countP_cons, sumList_cons, ih]
        cases G.adj u w <;> simp <;> omega
    rw [h1 A B, h1 B A, sumList_comm]
    apply sumList_congr; intro w _
    apply sumList_congr; intro u _
    rw [G.symm u w]
  have hB_le : sumList B (fun w => A.countP (G.adj w)) ≤ sumList B (fun w => S.countP (G.adj w)) := by
    apply sumList_le; intro w _
    have := hcount_split w
    omega
  change subsetTwoEdges G S ≤ subsetTwoEdges G A + 2 * sumList B (fun u => S.countP (G.adj u))
  unfold subsetTwoEdges
  rw [hsum_split (fun u => S.countP (G.adj u))]
  have hA_split : sumList A (fun u => S.countP (G.adj u)) =
      sumList A (fun u => A.countP (G.adj u)) + sumList A (fun u => B.countP (G.adj u)) := by
    rw [← sumList_add]
    exact sumList_congr A _ _ (fun u _ => hcount_split u)
  rw [hA_split, hAB_eq]
  omega

/-- Turán's theorem on any `Nodup` vertex subset `S` by induction on `r`. -/
private theorem turan_subset {n : Nat} (G : SimpleGraph n) :
    ∀ (r : Nat), 1 ≤ r → ∀ (S : List (Fin n)), S.Nodup → SubsetCliqueFree G S (r + 1) →
      r * subsetTwoEdges G S ≤ (r - 1) * (S.length * S.length) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r' ih =>
    intro _ S hnd hcf
    cases r' with
    | zero =>
      have hzero : subsetTwoEdges G S = 0 := by
        unfold subsetTwoEdges
        have h0 : ∀ u ∈ S, S.countP (G.adj u) = 0 := by
          intro u hu
          rw [List.countP_eq_zero]
          intro v hv huv
          have hne : u ≠ v := by intro heq; subst heq; rw [G.irrefl] at huv; cases huv
          apply hcf
          refine ⟨[u, v], ?_, rfl, ?_, ?_⟩
          · simp [List.nodup_cons, hne]
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · intro x hx y hy hxy
            simp at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact absurd rfl hxy
            · exact huv
            · rw [G.symm]; exact huv
            · exact absurd rfl hxy
        rw [sumList_congr S _ (fun _ => 0) h0, sumList_const]
        simp
      rw [hzero]; simp
    | succ r'' =>
      by_cases hS : S = []
      · subst hS; simp [subsetTwoEdges, sumList]
      · obtain ⟨v, hvS, hvmax⟩ := exists_max_deg_in_subset G S S hS
        let A := S.filter (G.adj v)
        let B := S.filter (fun u => !G.adj v u)
        let d := A.length
        have hd_eq : d = S.countP (G.adj v) := by
          simp [d, A, List.countP_eq_length_filter]
        have hlen_split : A.length + B.length = S.length := by
          have hgen : ∀ (L : List (Fin n)) (p : Fin n → Bool),
              (L.filter p).length + (L.filter (fun u => !p u)).length = L.length := by
            intro L p
            induction L with
            | nil => simp
            | cons w t iht =>
              simp only [List.filter_cons, List.length_cons]
              cases p w <;> simp <;> omega
          exact hgen S (G.adj v)
        have hA_cf : SubsetCliqueFree G A (r'' + 2) := by
          rintro ⟨C, hndC, hlenC, hsubC, hclC⟩
          have hv_not_C : v ∉ C := by
            intro hvC
            have hvA := hsubC v hvC
            have hvv := (List.mem_filter.mp hvA).2
            rw [G.irrefl] at hvv; cases hvv
          apply hcf
          refine ⟨v :: C, List.nodup_cons.mpr ⟨hv_not_C, hndC⟩, by simp [hlenC], ?_, ?_⟩
          · intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | huC
            · exact hvS
            · exact (List.mem_filter.mp (hsubC u huC)).1
          · intro u hu w hw huw
            simp only [List.mem_cons] at hu hw
            rcases hu with rfl | huC <;> rcases hw with rfl | hwC
            · exact absurd rfl huw
            · exact (List.mem_filter.mp (hsubC w hwC)).2
            · rw [G.symm]; exact (List.mem_filter.mp (hsubC u huC)).2
            · exact hclC u huC w hwC huw
        have hA_turan : (r'' + 1) * subsetTwoEdges G A ≤ r'' * (d * d) := by
          have := ih (by omega) A (hnd.filter _) hA_cf
          simpa [d] using this
        have hB_sum : sumList B (fun u => S.countP (G.adj u)) ≤ B.length * d := by
          have h1 := sumList_le B (fun u => S.countP (G.adj u)) (fun _ => d)
            (fun u hu => by rw [hd_eq]; exact hvmax u (List.mem_filter.mp hu).1)
          rw [sumList_const] at h1
          exact h1
        have hsplit : subsetTwoEdges G S ≤ subsetTwoEdges G A + 2 * sumList B (fun u => S.countP (G.adj u)) :=
          subsetTwoEdges_split G S v
        have hkey : (r'' + 2) * (r'' + 1) * subsetTwoEdges G S ≤
            (r'' + 1) * ((r'' + 1) * (S.length * S.length)) := by
          have h1 : (r'' + 1) * subsetTwoEdges G S ≤
              r'' * (d * d) + (r'' + 1) * (2 * (B.length * d)) := by
            have ha := Nat.mul_le_mul_left (r'' + 1) hsplit
            rw [Nat.mul_add] at ha
            have hb := Nat.mul_le_mul_left (r'' + 1) (Nat.mul_le_mul_left 2 hB_sum)
            omega
          have h2 : (r'' + 2) * (r'' + 1) * subsetTwoEdges G S ≤
              (r'' + 2) * (r'' * (d * d)) + (r'' + 2) * ((r'' + 1) * (2 * (B.length * d))) := by
            rw [Nat.mul_assoc, ← Nat.mul_add]
            exact Nat.mul_le_mul_left (r'' + 2) h1
          have halg : (r'' + 2) * (r'' * (d * d)) + (r'' + 2) * ((r'' + 1) * (2 * (B.length * d))) ≤
              (r'' + 1) * ((r'' + 1) * (S.length * S.length)) := by
            have hB_eq : (B.length : Int) = (S.length : Int) - (d : Int) := by
              have : d + B.length = S.length := hlen_split
              omega
            let R : Int := (r'' : Int) + 1
            let D : Int := d
            let N : Int := S.length
            have hsq : 0 ≤ ((R + 1) * D - R * N) * ((R + 1) * D - R * N) :=
              int_sq_nonneg _
            have hid : ((R + 1) * D - R * N) * ((R + 1) * D - R * N) =
                R * (R * (N * N)) -
                  ((R + 1) * ((R - 1) * (D * D)) + (R + 1) * (R * (2 * ((N - D) * D)))) := by
              have e1 : ((R + 1) * D - R * N) * ((R + 1) * D - R * N) =
                  ((R + 1) * D) * ((R + 1) * D) - 2 * (((R + 1) * D) * (R * N)) + (R * N) * (R * N) := by
                rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (R * N) ((R + 1) * D)]
                omega
              have e2 : ((R + 1) * D) * ((R + 1) * D) = (R * R + 2 * R + 1) * (D * D) := by
                rw [Int.mul_assoc, ← Int.mul_assoc D (R + 1) D, Int.mul_comm D (R + 1),
                    Int.mul_assoc (R + 1) D D, ← Int.mul_assoc (R + 1) (R + 1) (D * D)]
                have hrr : (R + 1) * (R + 1) = R * R + 2 * R + 1 := by
                  rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
                rw [hrr]
              have e3 : (R + 1) * ((R - 1) * (D * D)) = (R * R - 1) * (D * D) := by
                rw [← Int.mul_assoc]
                have hrr : (R + 1) * (R - 1) = R * R - 1 := by
                  rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
                rw [hrr]
              have e4 : (R + 1) * (R * (2 * ((N - D) * D))) =
                  2 * (((R + 1) * D) * (R * N)) - (2 * R * R + 2 * R) * (D * D) := by
                rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
                have t1 : (R + 1) * (R * (2 * (N * D))) = 2 * (((R + 1) * D) * (R * N)) := by
                  rw [Int.mul_comm N D, ← Int.mul_assoc 2 D N, Int.mul_comm 2 D,
                      ← Int.mul_assoc R (D * 2) N, Int.mul_comm R (D * 2),
                      Int.mul_assoc (D * 2) R N, ← Int.mul_assoc (R + 1) (D * 2) (R * N),
                      Int.mul_comm D 2, ← Int.mul_assoc (R + 1) 2 D, Int.mul_comm (R + 1) 2,
                      Int.mul_assoc 2 (R + 1) D, Int.mul_assoc 2 ((R + 1) * D) (R * N)]
                have t2 : (R + 1) * (R * (2 * (D * D))) = (2 * R * R + 2 * R) * (D * D) := by
                  rw [← Int.mul_assoc R 2 (D * D), ← Int.mul_assoc (R + 1) (R * 2) (D * D)]
                  have hrr : (R + 1) * (R * 2) = 2 * R * R + 2 * R := by
                    rw [Int.add_mul, Int.one_mul, Int.mul_comm R 2, ← Int.mul_assoc R 2 R,
                        Int.mul_comm R 2]
                  rw [hrr]
                rw [t1, t2]
              have e5 : (R * N) * (R * N) = R * (R * (N * N)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc N R N, Int.mul_comm N R, Int.mul_assoc R N N]
              have e6 : (R * R + 2 * R + 1) * (D * D) =
                  (2 * R * R + 2 * R) * (D * D) - (R * R - 1) * (D * D) := by
                rw [← Int.sub_mul]
                have hrr : R * R + 2 * R + 1 = (2 * R * R + 2 * R) - (R * R - 1) := by
                  have h2r : 2 * R * R = R * R + R * R := by rw [Int.mul_assoc]; omega
                  omega
                rw [hrr]
              rw [e1, e2, e3, e4, e5, e6]
              omega
            have hle_int : (R + 1) * ((R - 1) * (D * D)) + (R + 1) * (R * (2 * ((N - D) * D))) ≤
                R * (R * (N * N)) := by omega
            have hcast1 : ((r'' + 2 : Nat) : Int) = R + 1 := by simp [R]; omega
            have hcast2 : ((r'' + 1 : Nat) : Int) = R := by simp [R]
            have hcast3 : ((r'' : Nat) : Int) = R - 1 := by simp [R]
            apply Int.ofNat_le.mp
            simp only [Int.natCast_add, Int.natCast_mul]
            change ((r'' + 2 : Nat) : Int) * (((r'' : Nat) : Int) * (D * D)) +
                ((r'' + 2 : Nat) : Int) * (((r'' + 1 : Nat) : Int) * (2 * ((B.length : Int) * D))) ≤
                ((r'' + 1 : Nat) : Int) * (((r'' + 1 : Nat) : Int) * (N * N))
            rw [hcast1, hcast2, hcast3, hB_eq]
            exact hle_int
          exact Nat.le_trans h2 halg
        have hpos : 0 < r'' + 1 := Nat.succ_pos r''
        have hkey' : ((r'' + 2) * subsetTwoEdges G S) * (r'' + 1) ≤
            ((r'' + 1) * (S.length * S.length)) * (r'' + 1) := by
          have hl : ((r'' + 2) * subsetTwoEdges G S) * (r'' + 1) =
              (r'' + 2) * (r'' + 1) * subsetTwoEdges G S := by
            rw [Nat.mul_assoc, Nat.mul_comm (subsetTwoEdges G S) (r'' + 1), ← Nat.mul_assoc]
          have hr : ((r'' + 1) * (S.length * S.length)) * (r'' + 1) =
              (r'' + 1) * ((r'' + 1) * (S.length * S.length)) := by
            rw [Nat.mul_comm]
          rw [hl, hr]
          exact hkey
        exact Nat.le_of_mul_le_mul_right hkey' hpos

/-- **Theorem 189b (Turán's Theorem, 1941)**:
    For every `r ≥ 1`, every `K_{r+1}`-free simple graph `G` on `n` vertices satisfies
    `r * twoEdges G ≤ (r - 1) * n²` (equivalently `|E| ≤ (1 - 1/r) * n² / 2`). -/
theorem turan_theorem {n : Nat} (G : SimpleGraph n) (r : Nat) (hr : 1 ≤ r)
    (hcf : CliqueFree G (r + 1)) :
    r * twoEdges G ≤ (r - 1) * (n * n) := by
  have hscf : SubsetCliqueFree G (List.finRange n) (r + 1) := by
    rintro ⟨C, hndC, hlenC, _, hclC⟩
    exact hcf ⟨C, hndC, hlenC, hclC⟩
  have h := turan_subset G r hr (List.finRange n) (List.nodup_finRange n) hscf
  unfold twoEdges deg
  simpa [subsetTwoEdges, List.length_finRange] using h

#print axioms mantel_theorem
#print axioms turan_theorem

end ComplexityTheory.MantelTuranExtremal
