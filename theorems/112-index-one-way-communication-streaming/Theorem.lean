/-
  Theorem 112: One-Way Communication Lower Bound for INDEX_n & Streaming Space Bound
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  In the one-way communication problem `INDEX_n`:
    - Alice holds an `n`-bit string `x : Fin n → Bool` and sends a single message
      `msg(x) ∈ Fin M` (`log₂ M` bits) to Bob.
    - Bob holds an index `i : Fin n` and must output `x i`.

  We formalize:
    1. `index_one_way_injective`: Any deterministic one-way protocol solving `INDEX_n`
       must have an injective message function `msg : (Fin n → Bool) → Fin M`.
    2. `index_one_way_lower_bound`: Therefore `2^n ≤ M` (requiring `≥ n` bits of
       one-way communication: `D^→(INDEX_n) ≥ n`).
    3. `streaming_set_membership_space_bound`: Any single-pass deterministic streaming
       algorithm with state space `Fin S` that processes a stream of subset elements
       from `Fin n` and answers membership queries `i ∈ stream?` must satisfy `2^n ≤ S`
       (i.e. `≥ n` bits of memory).
-/

namespace ComplexityTheory.IndexOneWayStreaming

/-- A deterministic one-way protocol for `INDEX_n` with message space `Fin M`. -/
structure OneWayIndexProtocol (n M : Nat) where
  alice : (Fin n → Bool) → Fin M
  bob : Fin M → Fin n → Bool
  correct : ∀ (x : Fin n → Bool) (i : Fin n), bob (alice x) i = x i

/-- Theorem 1 (Injectivity of `INDEX_n` Messages):
    Every correct deterministic one-way protocol for `INDEX_n` has an injective
    Alice message function. -/
theorem index_one_way_injective {n M : Nat} (P : OneWayIndexProtocol n M)
    (x y : Fin n → Bool) (h : P.alice x = P.alice y) : x = y := by
  funext i
  rw [← P.correct x i, ← P.correct y i, h]

/-- Enumerate all `2^n` Boolean vectors `Fin n → Bool`. -/
def consVec {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => match i with
  | ⟨0, _⟩ => b
  | ⟨k + 1, h⟩ => x ⟨k, Nat.lt_of_succ_lt_succ h⟩

def allVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allVecs n).map (consVec false) ++ (allVecs n).map (consVec true)

private theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [allVecs, ih, Nat.pow_succ]; omega

private theorem allVecs_nodup : ∀ n, (allVecs n).Nodup
  | 0 => by simp [allVecs]
  | n + 1 => by
    have hnd := allVecs_nodup n
    have hinj : ∀ b (x y : Fin n → Bool), consVec b x = consVec b y → x = y := by
      intro b x y h; funext i
      exact congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hmap_nd : ∀ b, ((allVecs n).map (consVec b)).Nodup := by
      intro b
      have aux : ∀ (l : List (Fin n → Bool)), l.Nodup → (l.map (consVec b)).Nodup := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h; rw [List.nodup_cons] at h
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih h.2⟩
          intro hmem; rw [List.mem_map] at hmem
          obtain ⟨c, hc, hca⟩ := hmem
          exact h.1 ((hinj b c a hca) ▸ hc)
      exact aux (allVecs n) hnd
    simp only [allVecs]
    rw [List.nodup_append]
    refine ⟨hmap_nd false, hmap_nd true, ?_⟩
    intro u hu v hv heq
    rw [List.mem_map] at hu hv
    obtain ⟨x, _, rfl⟩ := hu
    obtain ⟨y, _, rfl⟩ := hv
    have := congrFun heq ⟨0, Nat.zero_lt_succ n⟩
    simp [consVec] at this

private theorem nodup_subset_length_le {α : Type} [DecidableEq α]
    (L M : List α) (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ M) :
    L.length ≤ M.length := by
  induction L generalizing M with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have haM : a ∈ M := hsub a List.mem_cons_self
    let M' := M.erase a
    have hlenM' : M'.length + 1 = M.length := by
      have h1 : M'.length = M.length - 1 := List.length_erase_of_mem haM
      have hpos : 0 < M.length := by cases M with | nil => cases haM | cons _ _ => exact Nat.zero_lt_succ _
      omega
    have htM' : ∀ x ∈ t, x ∈ M' := fun x hx =>
      (List.mem_erase_of_ne (by intro h; subst h; exact hnd.1 hx)).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hrec := ih M' hnd.2 htM'
    simp only [List.length_cons]; omega

/-- Theorem 2 (One-Way Communication Lower Bound `D^→(INDEX_n) ≥ n`):
    Any deterministic one-way protocol solving `INDEX_n` with message space `Fin M`
    satisfies `2^n ≤ M` (so `M` requires at least `n` bits). -/
theorem index_one_way_lower_bound {n M : Nat} (P : OneWayIndexProtocol n M) :
    2 ^ n ≤ M := by
  have hmap_nd : ((allVecs n).map P.alice).Nodup := by
    have aux : ∀ (l : List (Fin n → Bool)), l.Nodup → (l.map P.alice).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h; rw [List.nodup_cons] at h
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hmem; rw [List.mem_map] at hmem
        obtain ⟨b, hb, hba⟩ := hmem
        exact h.1 ((index_one_way_injective P b a hba) ▸ hb)
    exact aux (allVecs n) (allVecs_nodup n)
  have hle := nodup_subset_length_le ((allVecs n).map P.alice) (List.finRange M)
    hmap_nd (fun m _ => List.mem_finRange m)
  rw [List.length_map, allVecs_length, List.length_finRange] at hle
  exact hle

/-- A single-pass deterministic streaming algorithm over universe `Fin n` with
    state space `Fin S` supporting exact set-membership queries. -/
structure StreamingMembershipAlg (n S : Nat) where
  init : Fin S
  update : Fin S → Fin n → Fin S
  query : Fin S → Fin n → Bool
  correct : ∀ (stream : List (Fin n)) (i : Fin n),
    query (stream.foldl update init) i = decide (i ∈ stream)

/-- Theorem 3 (Streaming Space Lower Bound via One-Way Reduction from `INDEX_n`):
    Any single-pass deterministic streaming algorithm answering exact membership
    queries over `Fin n` requires at least `2^n` states (`≥ n` bits of space). -/
theorem streaming_set_membership_space_bound {n S : Nat}
    (A : StreamingMembershipAlg n S) :
    2 ^ n ≤ S := by
  -- Reduce `INDEX_n` to `A`: Alice feeds the stream of elements `{i : x i = true}`
  -- into `A` and sends the resulting memory state `Fin S` to Bob.
  let P : OneWayIndexProtocol n S := {
    alice := fun x => ((List.finRange n).filter x).foldl A.update A.init
    bob := A.query
    correct := fun x i => by
      rw [A.correct]
      have hmem : i ∈ (List.finRange n).filter x ↔ x i = true := by
        simp [List.mem_filter, List.mem_finRange]
      cases hxi : x i with
      | true => simp [hmem.mpr hxi]
      | false =>
        have hnot : i ∉ (List.finRange n).filter x := by
          intro hm; have := hmem.mp hm; rw [hxi] at this; cases this
        simp [hnot]
  }
  exact index_one_way_lower_bound P

end ComplexityTheory.IndexOneWayStreaming

#print axioms ComplexityTheory.IndexOneWayStreaming.index_one_way_injective
#print axioms ComplexityTheory.IndexOneWayStreaming.index_one_way_lower_bound
#print axioms ComplexityTheory.IndexOneWayStreaming.streaming_set_membership_space_bound
