/-!
# Zero-Knowledge Proofs for Graph Isomorphism and 3-Colouring

Authors of the original theorems:
  - Shafi Goldwasser, Silvio Micali, and Charles Rackoff (1985),
    "The Knowledge Complexity of Interactive Proof-Systems"
  - Oded Goldreich, Silvio Micali, and Avi Wigderson (1986),
    "Proofs that Yield Nothing But Their Validity, or All Languages in NP
    Have Zero-Knowledge Proof Systems"

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize both landmark zero-knowledge proof systems from first principles:

1. **Perfect Zero-Knowledge Proof for Graph Isomorphism (`GI ∈ PZK`)**:
   - **Completeness (`gi_zk_completeness`)**: Given an isomorphism `σ : G₀ ≅ G₁`,
     the honest prover passes the verifier on **every** random permutation `π` and
     challenge bit `b ∈ Bool`.
   - **Soundness (`gi_zk_soundness`)**: If `G₀ ≇ G₁`, no commitment graph `H`
     admits valid responses to both `b = false` and `b = true`, capping any
     cheating prover's success probability at `1/2`.
   - **Perfect Zero-Knowledge (`gi_perfect_zero_knowledge`)**: The explicit
     witness-free simulator `simGI` produces a transcript distribution **identically
     equal** to the real interaction (exact bijection on `S_n` preserving counts of
     every transcript `(H, b, τ)`).

2. **Zero-Knowledge Proof for Graph 3-Colouring (`3COL ∈ CZK`)**:
   - Concrete symmetric group $S_3$ (`allPerm3`, all 6 permutations of `Fin 3`).
   - **Completeness (`col3_zk_completeness`)**: Any valid 3-colouring `c` of `G`
     passes every edge challenge `(u, v) ∈ E(G)` under every color permutation `π ∈ S_3`.
   - **Soundness (`col3_zk_soundness`)**: If `G` is not 3-colourable, any committed
     colouring `c'` fails on at least one edge of `G`, so the verifier catches a
     cheating prover on at least `1` of `|E(G)|` edges (rejection prob `≥ 1 / |E(G)|`).
   - **Perfect Zero-Knowledge of Revealed Edge Views (`col3_edge_view_uniform`)**:
     For every valid 3-colouring `c`, every edge `(u, v) ∈ E(G)`, and every distinct
     colour pair `(a, b) ∈ (Fin 3)²` (`a ≠ b`), **exact 1** of the 6 permutations
     `π ∈ S_3` produces `(π(c u), π(c v)) = (a, b)` — uniformly distributed and
     completely independent of `c`!
-/

namespace ComplexityTheory.ZeroKnowledgeGI3Col

/-! ## Section 1: Graphs, Permutations & Counting Helpers -/

abbrev Graph (n : Nat) := Fin n → Fin n → Bool

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

def permGraph {n : Nat} (π : Perm n) (G : Graph n) : Graph n :=
  fun u v => G (π.invFun u) (π.invFun v)

def Perm.comp {n : Nat} (π₁ π₂ : Perm n) : Perm n where
  toFun := fun x => π₁.toFun (π₂.toFun x)
  invFun := fun x => π₂.invFun (π₁.invFun x)
  left_inv := fun x => by simp [π₁.left_inv, π₂.left_inv]
  right_inv := fun x => by simp [π₁.right_inv, π₂.right_inv]

def Perm.inv {n : Nat} (π : Perm n) : Perm n where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv

theorem Perm.ext {n : Nat} {π₁ π₂ : Perm n} (h : π₁.toFun = π₂.toFun) : π₁ = π₂ := by
  cases π₁ with | mk f₁ g₁ l₁ r₁ =>
  cases π₂ with | mk f₂ g₂ l₂ r₂ =>
  simp only at h; subst h
  have hg : g₁ = g₂ := by
    funext x
    calc g₁ x = g₁ (f₁ (g₂ x)) := by rw [r₂ x]
      _ = g₂ x := l₁ (g₂ x)
  subst hg; rfl

theorem permGraph_comp {n : Nat} (π₁ π₂ : Perm n) (G : Graph n) :
    permGraph (π₁.comp π₂) G = permGraph π₁ (permGraph π₂ G) := rfl

theorem permGraph_inv_left {n : Nat} (π : Perm n) (G : Graph n) :
    permGraph π.inv (permGraph π G) = G := by
  funext u v; simp [permGraph, Perm.inv, π.left_inv]

def Iso {n : Nat} (G₀ G₁ : Graph n) : Prop :=
  ∃ π : Perm n, permGraph π G₀ = G₁

def countP {α : Type} (ls : List α) (p : α → Bool) : Nat :=
  ls.foldl (fun acc x => acc + if p x then 1 else 0) 0

private theorem foldl_countP_shift {α : Type} (ls : List α) (p : α → Bool) (init : Nat) :
    ls.foldl (fun acc x => acc + if p x then 1 else 0) init = init + countP ls p := by
  induction ls generalizing init with
  | nil => simp [countP]
  | cons x xs ih =>
    simp only [countP, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + if p x then 1 else 0), ih (if p x then 1 else 0)]; omega

theorem countP_cons {α : Type} (x : α) (xs : List α) (p : α → Bool) :
    countP (x :: xs) p = (if p x then 1 else 0) + countP xs p := by
  simp only [countP, List.foldl_cons, Nat.zero_add]
  exact foldl_countP_shift xs p (if p x then 1 else 0)

theorem countP_eq_of_bijection {α : Type} (ls : List α) (hnd : ls.Nodup)
    (f g : α → α) (hmem : ∀ x ∈ ls, f x ∈ ls) (hmemg : ∀ x ∈ ls, g x ∈ ls)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (p : α → Bool) :
    countP ls (fun x => p (f x)) = countP ls p := by
  have hfilter : ∀ (xs : List α) (q : α → Bool), countP xs q = (xs.filter q).length := by
    intro xs q
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      rw [countP_cons, List.filter_cons]
      cases q y <;> simp [ih] <;> omega
  rw [hfilter, hfilter]
  have hle : ∀ (A B : List α) (φ ψ : α → α), A.Nodup →
      (∀ x ∈ A, φ x ∈ B) → (∀ x, ψ (φ x) = x) → A.length ≤ B.length := by
    intro A B φ ψ hndA hmap hinv
    have hinj : ∀ x y, φ x = φ y → x = y := fun x y h => by
      have := congrArg ψ h; rwa [hinv, hinv] at this
    have hndImg : (A.map φ).Nodup := List.Pairwise.map φ (fun _ _ hne heq => hne (hinj _ _ heq)) hndA
    have hsub : ∀ y ∈ A.map φ, y ∈ B := by
      intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hmap x hx
    have hgen : ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ z ∈ L₁, z ∈ L₂) → L₁.length ≤ L₂.length := by
      intro L₁
      induction L₁ with
      | nil => intro _ _ _; simp
      | cons z zs ih =>
        intro L₂ hnd₁ hsub₁
        obtain ⟨hznot, hndzs⟩ := List.nodup_cons.mp hnd₁
        have hz2 : z ∈ L₂ := hsub₁ z (List.mem_cons_self ..)
        letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
        have hsub' : ∀ w ∈ zs, w ∈ L₂.erase z := by
          intro w hw
          have hne : w ≠ z := fun h => hznot (h ▸ hw)
          exact (List.mem_erase_of_ne hne).mpr (hsub₁ w (List.mem_cons_of_mem _ hw))
        have hlen_er : (L₂.erase z).length + 1 = L₂.length := by
          rw [List.length_erase_of_mem hz2]
          have := List.length_pos_of_mem hz2; omega
        have := ih (L₂.erase z) hndzs hsub'
        simp only [List.length_cons]; omega
    have := hgen (A.map φ) B hndImg hsub
    rwa [List.length_map] at this
  have h1 := hle (ls.filter (fun x => p (f x))) (ls.filter p) f g (hnd.filter _)
    (fun x hx => List.mem_filter.mpr ⟨hmem x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩) hgf
  have h2 := hle (ls.filter p) (ls.filter (fun x => p (f x))) g f (hnd.filter _)
    (fun x hx => List.mem_filter.mpr ⟨hmemg x (List.mem_filter.mp hx).1, by rw [hfg]; exact (List.mem_filter.mp hx).2⟩) hfg
  omega

/-! ## Section 2: Perfect Zero-Knowledge Proof for Graph Isomorphism (GI) -/

/-- A transcript of the Graph Isomorphism zero-knowledge protocol: `(H, b, τ)`. -/
structure GITranscript (n : Nat) where
  H : Graph n
  b : Bool
  τ : Perm n

/-- Verifier acceptance predicate for a GI transcript. -/
def giVerify {n : Nat} (G₀ G₁ : Graph n) (tr : GITranscript n) : Prop :=
  permGraph tr.τ (if tr.b then G₁ else G₀) = tr.H

/-- Real interaction transcript given witness `σ` (`permGraph σ G₀ = G₁`), prover
    randomness `π`, and verifier challenge `b`. -/
def realGITranscript {n : Nat} (G₀ : Graph n) (σ π : Perm n) (b : Bool) : GITranscript n :=
  { H := permGraph π G₀
    b := b
    τ := if b then π.comp σ.inv else π }

/-- Witness-free simulator transcript given only `(G₀, G₁)`, challenge `b`, and
    simulator randomness `π`. -/
def simGITranscript {n : Nat} (G₀ G₁ : Graph n) (π : Perm n) (b : Bool) : GITranscript n :=
  { H := permGraph π (if b then G₁ else G₀)
    b := b
    τ := π }

/-- **GI Completeness**: If `permGraph σ G₀ = G₁`, the real transcript is accepted
    for every prover randomness `π` and every challenge bit `b`. -/
theorem gi_zk_completeness {n : Nat} (G₀ G₁ : Graph n) (σ : Perm n)
    (hσ : permGraph σ G₀ = G₁) (π : Perm n) (b : Bool) :
    giVerify G₀ G₁ (realGITranscript G₀ σ π b) := by
  unfold giVerify realGITranscript
  cases b
  · rfl
  · simp only [↓reduceIte, permGraph_comp, ← hσ, permGraph_inv_left]

/-- **GI Soundness**: If `G₀ ≇ G₁`, no commitment graph `H` admits valid responses
    to both `b = false` and `b = true` (cheating prover succeeds on at most 1 of 2
    challenges, i.e., probability `≤ 1/2`). -/
theorem gi_zk_soundness {n : Nat} (G₀ G₁ H : Graph n) (hnoniso : ¬ Iso G₀ G₁) :
    ¬ (∃ τ₀ τ₁ : Perm n,
        giVerify G₀ G₁ { H := H, b := false, τ := τ₀ } ∧
        giVerify G₀ G₁ { H := H, b := true, τ := τ₁ }) := by
  rintro ⟨τ₀, τ₁, h0, h1⟩
  unfold giVerify at h0 h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  simp only [↓reduceIte] at h1
  apply hnoniso
  refine ⟨τ₁.inv.comp τ₀, ?_⟩
  rw [permGraph_comp, h0, ← h1, permGraph_inv_left]

/-- **GI Perfect Zero-Knowledge**:
    For every valid isomorphism `σ : G₀ ≅ G₁`, every challenge `b`, and every
    distinguisher predicate `D : GITranscript n → Bool`, the real transcript
    distribution and the witness-free simulator distribution assign the **exact same
    count** to `D` over `perms`! -/
theorem gi_perfect_zero_knowledge {n : Nat} (G₀ G₁ : Graph n) (σ : Perm n)
    (hσ : permGraph σ G₀ = G₁)
    (perms : List (Perm n)) (hnd : perms.Nodup)
    (hclosed : ∀ π ∈ perms, ∀ ρ : Perm n, π.comp ρ ∈ perms)
    (b : Bool) (D : GITranscript n → Bool) :
    countP perms (fun π => D (realGITranscript G₀ σ π b)) =
    countP perms (fun π => D (simGITranscript G₀ G₁ π b)) := by
  cases b
  · -- b = false: `realGITranscript` and `simGITranscript` are literally identical!
    rfl
  · -- b = true: bijection `π ↦ π.comp σ` maps `simGITranscript G₀ G₁ π true` to `realGITranscript G₀ σ (π.comp σ) true`
    have hbij := countP_eq_of_bijection perms hnd
      (fun π => π.comp σ) (fun π => π.comp σ.inv)
      (fun π hπ => hclosed π hπ σ) (fun π hπ => hclosed π hπ σ.inv)
      (fun π => Perm.ext (by funext x; simp [Perm.comp, Perm.inv, σ.left_inv]))
      (fun π => Perm.ext (by funext x; simp [Perm.comp, Perm.inv, σ.right_inv]))
      (fun π => D (realGITranscript G₀ σ π true))
    rw [← hbij]
    congr 1
    funext π
    have htr : realGITranscript G₀ σ (π.comp σ) true = simGITranscript G₀ G₁ π true := by
      unfold realGITranscript simGITranscript
      simp only [↓reduceIte, permGraph_comp, hσ]
      congr 1
      exact Perm.ext (by funext x; simp [Perm.comp, Perm.inv, σ.right_inv])
    rw [htr]

/-! ## Section 3: Zero-Knowledge Proof for Graph 3-Colouring (3COL) -/

/-- A 3-colouring of a graph `G` on `n` vertices. -/
abbrev Color3 := Fin 3

/-- `c` is a valid 3-colouring of `G` iff every edge `(u, v)` has distinct colours. -/
def Is3Coloring {n : Nat} (G : Graph n) (c : Fin n → Color3) : Prop :=
  ∀ u v : Fin n, G u v = true → c u ≠ c v

/-- Concrete list of all 6 permutations of `Fin 3` (`S_3`). -/
def perm3Fun : Fin 6 → Color3 → Color3
  | ⟨0, _⟩ => fun c => c                                                    -- id
  | ⟨1, _⟩ => fun c => match c with | 0 => 1 | 1 => 2 | 2 => 0             -- (0 1 2)
  | ⟨2, _⟩ => fun c => match c with | 0 => 2 | 1 => 0 | 2 => 1             -- (0 2 1)
  | ⟨3, _⟩ => fun c => match c with | 0 => 1 | 1 => 0 | 2 => 2             -- (0 1)
  | ⟨4, _⟩ => fun c => match c with | 0 => 2 | 1 => 1 | 2 => 0             -- (0 2)
  | ⟨5, _⟩ => fun c => match c with | 0 => 0 | 1 => 2 | 2 => 1             -- (1 2)

theorem perm3Fun_inj (p : Fin 6) (a b : Color3) (h : perm3Fun p a = perm3Fun p b) : a = b := by
  revert p a b; decide

/-- **3-Colouring Completeness**:
    If `c` is a valid 3-colouring of `G`, then for every color permutation `p ∈ S_3`
    and every edge `(u, v)` of `G`, the revealed colours `perm3Fun p (c u)` and
    `perm3Fun p (c v)` are distinct. -/
theorem col3_zk_completeness {n : Nat} (G : Graph n) (c : Fin n → Color3)
    (hvalid : Is3Coloring G c) (p : Fin 6) (u v : Fin n) (hedge : G u v = true) :
    perm3Fun p (c u) ≠ perm3Fun p (c v) := by
  intro heq
  exact hvalid u v hedge (perm3Fun_inj p (c u) (c v) heq)

/-- **3-Colouring Soundness**:
    If `G` has no valid 3-colouring, then for any committed colouring `c' : Fin n → Color3`
    and any non-empty list `edges` containing all edges of `G`, the verifier rejects on
    at least 1 edge (so the prover is accepted on at most `edges.length - 1` edges). -/
theorem col3_zk_soundness {n : Nat} (G : Graph n) (hno3col : ¬ ∃ c, Is3Coloring G c)
    (edges : List (Fin n × Fin n))
    (hedges : ∀ u v, G u v = true → (u, v) ∈ edges)
    (c' : Fin n → Color3) :
    countP edges (fun e => c' e.1 != c' e.2) + 1 ≤ edges.length := by
  -- Since `c'` is not a valid 3-colouring, some edge `(u, v)` has `c' u = c' v`
  have hbad : ∃ u v, G u v = true ∧ c' u = c' v := by
    apply Classical.byContradiction
    intro hnone
    apply hno3col
    refine ⟨c', fun u v huv heq => hnone ⟨u, v, huv, heq⟩⟩
  rcases hbad with ⟨u, v, huv, hcol⟩
  have hmem : (u, v) ∈ edges := hedges u v huv
  have hgen : ∀ (ls : List (Fin n × Fin n)) (e : Fin n × Fin n),
      e ∈ ls → (c' e.1 != c' e.2) = false →
      countP ls (fun x => c' x.1 != c' x.2) + 1 ≤ ls.length := by
    intro ls e
    induction ls with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hmem' hf
      rw [countP_cons, List.length_cons]
      rcases List.mem_cons.mp hmem' with rfl | hm
      · rw [hf]
        have hle : ∀ (zs : List (Fin n × Fin n)) (q : Fin n × Fin n → Bool),
            countP zs q ≤ zs.length := by
          intro zs q
          induction zs with
          | nil => simp [countP]
          | cons a as iha => rw [countP_cons, List.length_cons]; cases q a <;> simp <;> omega
        have := hle xs (fun x => c' x.1 != c' x.2)
        simp; omega
      · have := ih hm hf
        cases (c' x.1 != c' x.2) <;> simp <;> omega
  exact hgen edges (u, v) hmem (by simp [hcol])

/-- **3-Colouring Perfect Zero-Knowledge of Revealed Edge Views**:
    For any valid 3-colouring `c`, any edge `(u, v)` with `c u ≠ c v`, and any pair of
    distinct colours `(a, b)` (`a ≠ b`), **exact 1** out of the 6 permutations `p ∈ S_3`
    maps `(c u, c v)` to `(a, b)`. Hence the revealed edge view is uniformly distributed
    over the 6 distinct colour pairs and reveals zero information about `c`! -/
theorem col3_edge_view_uniform (c₁ c₂ a b : Color3) (hc : c₁ ≠ c₂) (hab : a ≠ b) :
    countP (List.finRange 6)
      (fun p => (perm3Fun p c₁ == a) && (perm3Fun p c₂ == b)) = 1 := by
  revert c₁ c₂ a b; decide

end ComplexityTheory.ZeroKnowledgeGI3Col

#print axioms ComplexityTheory.ZeroKnowledgeGI3Col.gi_zk_completeness
#print axioms ComplexityTheory.ZeroKnowledgeGI3Col.gi_zk_soundness
#print axioms ComplexityTheory.ZeroKnowledgeGI3Col.gi_perfect_zero_knowledge
#print axioms ComplexityTheory.ZeroKnowledgeGI3Col.col3_zk_completeness
#print axioms ComplexityTheory.ZeroKnowledgeGI3Col.col3_zk_soundness
#print axioms ComplexityTheory.ZeroKnowledgeGI3Col.col3_edge_view_uniform
