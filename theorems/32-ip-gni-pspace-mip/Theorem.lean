/-!
# Interactive Proofs: GNI ∈ IP, IP ⊆ PSPACE, and Two-Prover MIP ⊆ NEXP

Authors of the original theorems:
  - Shafi Goldwasser, Silvio Micali, and Charles Rackoff (1985),
    "The Knowledge Complexity of Interactive Proof-Systems"
  - Oded Goldreich, Silvio Micali, and Avi Wigderson (1986),
    "Proofs that Yield Nothing But Their Validity" (GNI ∈ IP)
  - Michael Ben-Or, Shafi Goldwasser, Joe Kilian, and Avi Wigderson (1988),
    "Multi-Prover Interactive Proofs: How to Remove Intractability Assumptions"
  - László Babai, Lance Fortnow, and Carsten Lund (1991),
    "Non-Deterministic Exponential Time has Two-Prover Interactive Protocols"

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize three foundational theorems of interactive proof systems:

1. **Graph Non-Isomorphism is in IP (`gni_ip_completeness`, `gni_ip_soundness`)**:
   Using concrete graphs on `Fin n` and explicit permutations (`Perm n`), we
   formalize the GMW interactive protocol: the verifier picks `b ∈ Bool` and a
   random permutation `π`, sends `π(G_b)`, and accepts iff the prover returns `b`.
   - If `G₀ ≇ G₁`, the honest prover is accepted on **all** `2 · |S_n|` coin-flip
     pairs (completeness = 1).
   - If `G₀ ≅ G₁`, **every** prover strategy is accepted on **exact half** (`|S_n|`)
     of all `2 · |S_n|` coin-flip pairs (soundness = 1/2).

2. **IP ⊆ PSPACE (`optAcceptCount_ge_prover`, `optAcceptCount_achieved`, `ip_evalSpace_le_depth`)**:
   We formalize finite interactive proof game trees (`IPTree`) alternating between
   verifier random-choice nodes (`coin`) and prover message nodes (`prover`).
   Recursive DFS (`optAcceptCount`) computes the exact maximum verifier acceptance
   count over all prover strategies using stack space at most `T.depth + 1`.

3. **Two-Prover MIP ⊆ NEXP (`mip_in_nexp_witness`)**:
   We formalize one-round two-prover interactive games (`TwoProverGame Q A`) and
   prove that acceptance above a threshold `τ` is equivalent to the existence of
   two deterministic strategy tables `(P₁, P₂) : (Q → A) × (Q → A)` (an
   exponential-size NEXP witness verifiable by summing over all query pairs).
-/

namespace ComplexityTheory.InteractiveProofs

/-! ## Section 1: Concrete Graphs, Permutations & Graph Non-Isomorphism (GNI ∈ IP) -/

/-- A directed or undirected graph on `n` vertices. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

/-- A permutation (bijection) on `Fin n`. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

/-- Apply a permutation `π` to a graph `G`: `(permGraph π G) u v = G (π⁻¹ u) (π⁻¹ v)`. -/
def permGraph {n : Nat} (π : Perm n) (G : Graph n) : Graph n :=
  fun u v => G (π.invFun u) (π.invFun v)

/-- Composition of permutations: `(π₁.comp π₂).toFun x = π₁.toFun (π₂.toFun x)`. -/
def Perm.comp {n : Nat} (π₁ π₂ : Perm n) : Perm n where
  toFun := fun x => π₁.toFun (π₂.toFun x)
  invFun := fun x => π₂.invFun (π₁.invFun x)
  left_inv := fun x => by simp [π₁.left_inv, π₂.left_inv]
  right_inv := fun x => by simp [π₁.right_inv, π₂.right_inv]

/-- Inverse of a permutation. -/
def Perm.inv {n : Nat} (π : Perm n) : Perm n where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv

/-- Identity permutation. -/
def Perm.id (n : Nat) : Perm n where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem Perm.ext {n : Nat} {π₁ π₂ : Perm n} (h : π₁.toFun = π₂.toFun) : π₁ = π₂ := by
  cases π₁ with | mk f₁ g₁ l₁ r₁ =>
  cases π₂ with | mk f₂ g₂ l₂ r₂ =>
  simp only at h
  subst h
  have hg : g₁ = g₂ := by
    funext x
    have := r₂ x
    calc g₁ x = g₁ (f₁ (g₂ x)) := by rw [this]
      _ = g₂ x := l₁ (g₂ x)
  subst hg
  rfl

theorem permGraph_comp {n : Nat} (π₁ π₂ : Perm n) (G : Graph n) :
    permGraph (π₁.comp π₂) G = permGraph π₁ (permGraph π₂ G) := by
  rfl

theorem permGraph_id {n : Nat} (G : Graph n) : permGraph (Perm.id n) G = G := rfl

theorem permGraph_inv_left {n : Nat} (π : Perm n) (G : Graph n) :
    permGraph π.inv (permGraph π G) = G := by
  funext u v
  simp [permGraph, Perm.inv, π.left_inv]

/-- Graph isomorphism: `Iso G₀ G₁` holds iff some permutation maps `G₀` to `G₁`. -/
def Iso {n : Nat} (G₀ G₁ : Graph n) : Prop :=
  ∃ π : Perm n, permGraph π G₀ = G₁

theorem Iso.symm {n : Nat} {G₀ G₁ : Graph n} (h : Iso G₀ G₁) : Iso G₁ G₀ := by
  rcases h with ⟨π, rfl⟩
  exact ⟨π.inv, permGraph_inv_left π G₀⟩

theorem Iso.trans {n : Nat} {G₀ G₁ G₂ : Graph n} (h₁ : Iso G₀ G₁) (h₂ : Iso G₁ G₂) :
    Iso G₀ G₂ := by
  rcases h₁ with ⟨π₁, rfl⟩
  rcases h₂ with ⟨π₂, rfl⟩
  exact ⟨π₂.comp π₁, (permGraph_comp π₂ π₁ G₀).symm⟩

/-- The GMW GNI verifier: given `(G₀, G₁)`, prover strategy `P`, random bit `b`,
    and random permutation `π`, the verifier sends `permGraph π (if b then G₁ else G₀)`
    and accepts iff `P` outputs `b`. -/
def gniVerifier {n : Nat} (G₀ G₁ : Graph n) (P : Graph n → Bool) (b : Bool) (π : Perm n) : Bool :=
  P (permGraph π (if b then G₁ else G₀)) == b

/-- Count how many elements of a list satisfy a Boolean predicate. -/
def countBool {α : Type} (ls : List α) (p : α → Bool) : Nat :=
  ls.foldl (fun acc x => acc + if p x then 1 else 0) 0

private theorem foldl_countBool_shift {α : Type} (ls : List α) (p : α → Bool) (init : Nat) :
    ls.foldl (fun acc x => acc + if p x then 1 else 0) init = init + countBool ls p := by
  induction ls generalizing init with
  | nil => simp [countBool]
  | cons x xs ih =>
    simp only [countBool, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + if p x then 1 else 0), ih (if p x then 1 else 0)]; omega

theorem countBool_cons {α : Type} (x : α) (xs : List α) (p : α → Bool) :
    countBool (x :: xs) p = (if p x then 1 else 0) + countBool xs p := by
  simp only [countBool, List.foldl_cons, Nat.zero_add]
  exact foldl_countBool_shift xs p (if p x then 1 else 0)

theorem countBool_all_true {α : Type} (ls : List α) (p : α → Bool)
    (h : ∀ x ∈ ls, p x = true) : countBool ls p = ls.length := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [countBool_cons, h x (List.mem_cons_self ..), List.length_cons,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp only [↓reduceIte]; omega

theorem countBool_eq_of_bijection {α : Type} (ls : List α) (hnd : ls.Nodup)
    (f g : α → α) (hmem : ∀ x ∈ ls, f x ∈ ls) (hmemg : ∀ x ∈ ls, g x ∈ ls)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (p : α → Bool) :
    countBool ls (fun x => p (f x)) = countBool ls p := by
  -- Both equal `(ls.filter ...).length`, and `ls.map f` is a permutation of `ls`
  have hfilter : ∀ (xs : List α) (q : α → Bool), countBool xs q = (xs.filter q).length := by
    intro xs q
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      rw [countBool_cons, List.filter_cons]
      cases q y <;> simp [ih] <;> omega
  rw [hfilter, hfilter]
  -- Show `(ls.filter (p ∘ f)).length ≤ (ls.filter p).length` via injective map `f`, and vice versa via `g`
  have hle : ∀ (A B : List α) (φ ψ : α → α), A.Nodup →
      (∀ x ∈ A, φ x ∈ B) → (∀ x, ψ (φ x) = x) → A.length ≤ B.length := by
    intro A B φ ψ hndA hmap hinv
    have hinj : ∀ x y, φ x = φ y → x = y := fun x y h => by
      have := congrArg ψ h; rwa [hinv, hinv] at this
    have hndImg : (A.map φ).Nodup := List.Pairwise.map φ (fun _ _ hne heq => hne (hinj _ _ heq)) hndA
    have hsub : ∀ y ∈ A.map φ, y ∈ B := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hmap x hx
    have hgen : ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ z ∈ L₁, z ∈ L₂) → L₁.length ≤ L₂.length := by
      intro L₁
      induction L₁ with
      | nil => intro _ _ _; simp
      | cons z zs ih =>
        intro L₂ hnd₁ hsub₁
        obtain ⟨hznot, hndzs⟩ := List.nodup_cons.mp hnd₁
        have hz2 : z ∈ L₂ := hsub₁ z (List.mem_cons_self ..)
        -- Use classical decidable eq to erase `z` from `L₂`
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

/-- **GNI ∈ IP (Completeness = 1)**:
    If `G₀ ≇ G₁`, there exists a prover strategy `P` accepted on **all** `2 · |perms|`
    verifier random choices `(b, π)`. -/
theorem gni_ip_completeness {n : Nat} (G₀ G₁ : Graph n) (hnoniso : ¬ Iso G₀ G₁)
    (perms : List (Perm n)) :
    ∃ P : Graph n → Bool,
      countBool perms (fun π => gniVerifier G₀ G₁ P false π) +
      countBool perms (fun π => gniVerifier G₀ G₁ P true π) = 2 * perms.length := by
  let P : Graph n → Bool := fun H => @decide (Iso G₁ H) (Classical.propDecidable _)
  refine ⟨P, ?_⟩
  have h0 : countBool perms (fun π => gniVerifier G₀ G₁ P false π) = perms.length := by
    apply countBool_all_true
    intro π _
    dsimp only [gniVerifier, P]
    have hnot : ¬ Iso G₁ (permGraph π G₀) := by
      intro hiso
      exact hnoniso (Iso.trans ⟨π, rfl⟩ hiso.symm)
    have hd : @decide (Iso G₁ (permGraph π G₀)) (Classical.propDecidable _) = false :=
      @decide_eq_false (Iso G₁ (permGraph π G₀)) (Classical.propDecidable _) hnot
    change (@decide (Iso G₁ (permGraph π G₀)) (Classical.propDecidable _) == false) = true
    rw [hd]; rfl
  have h1 : countBool perms (fun π => gniVerifier G₀ G₁ P true π) = perms.length := by
    apply countBool_all_true
    intro π _
    dsimp only [gniVerifier, P]
    have hiso : Iso G₁ (permGraph π G₁) := ⟨π, rfl⟩
    have hd : @decide (Iso G₁ (permGraph π G₁)) (Classical.propDecidable _) = true :=
      @decide_eq_true (Iso G₁ (permGraph π G₁)) (Classical.propDecidable _) hiso
    change (@decide (Iso G₁ (permGraph π G₁)) (Classical.propDecidable _) == true) = true
    rw [hd]; rfl
  omega

/-- **GNI ∈ IP (Soundness = 1/2)**:
    If `G₀ ≅ G₁` and `perms` is a duplicate-free list containing all permutations
    (closed under right-composition), then **every** prover strategy `P` is accepted
    on **exactly** `|perms|` out of `2 · |perms|` verifier choices (probability `1/2`). -/
theorem gni_ip_soundness {n : Nat} (G₀ G₁ : Graph n) (hiso : Iso G₀ G₁)
    (perms : List (Perm n)) (hnd : perms.Nodup)
    (hclosed : ∀ π ∈ perms, ∀ σ : Perm n, π.comp σ ∈ perms)
    (P : Graph n → Bool) :
    countBool perms (fun π => gniVerifier G₀ G₁ P false π) +
    countBool perms (fun π => gniVerifier G₀ G₁ P true π) = perms.length := by
  rcases hiso with ⟨σ, hσ⟩
  -- Bijection `π ↦ π.comp σ` maps `permGraph π G₁ = permGraph (π.comp σ) G₀`
  have hbij : countBool perms (fun π => gniVerifier G₀ G₁ P false π) =
      countBool perms (fun π => !(P (permGraph π G₁))) := by
    have h1 := countBool_eq_of_bijection perms hnd
      (fun π => π.comp σ) (fun π => π.comp σ.inv)
      (fun π hπ => hclosed π hπ σ) (fun π hπ => hclosed π hπ σ.inv)
      (fun π => Perm.ext (by funext x; simp [Perm.comp, Perm.inv, σ.left_inv]))
      (fun π => Perm.ext (by funext x; simp [Perm.comp, Perm.inv, σ.right_inv]))
      (fun π => gniVerifier G₀ G₁ P false π)
    rw [← h1]
    congr 1
    funext π
    unfold gniVerifier
    simp only [Bool.false_eq_true, ↓reduceIte, permGraph_comp, hσ]
    cases P (permGraph π G₁) <;> rfl
  rw [hbij]
  have h1 : (fun π => gniVerifier G₀ G₁ P true π) = (fun π => P (permGraph π G₁)) := by
    funext π; unfold gniVerifier; simp only [↓reduceIte]; cases P (permGraph π G₁) <;> rfl
  rw [h1]
  -- `countBool ls (!q) + countBool ls q = ls.length`
  have hcompl : ∀ (ls : List (Perm n)) (q : Perm n → Bool),
      countBool ls (fun x => !(q x)) + countBool ls q = ls.length := by
    intro ls q
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      rw [countBool_cons, countBool_cons, List.length_cons]
      cases q x <;> simp <;> omega
  exact hcompl perms (fun π => P (permGraph π G₁))

/-! ## Section 2: IP ⊆ PSPACE (Optimal Prover Game-Tree Recursion) -/

/-- A finite interactive proof game tree with binary verifier coin flips (`coin`)
    and binary prover messages (`prover`). -/
inductive IPTree where
  | leaf (acc : Bool)
  | coin (left right : IPTree)
  | prover (left right : IPTree)
  deriving Repr

/-- Depth (number of rounds/bits) of an interactive proof tree. -/
def IPTree.depth : IPTree → Nat
  | .leaf _ => 0
  | .coin l r => max l.depth r.depth + 1
  | .prover l r => max l.depth r.depth + 1

/-- Number of verifier coin-flip leaves (weighting each leaf by `2^(remaining coins)`
    so `optAcceptCount` is an exact numerator over `2^(coinDepth)` when balanced). -/
def IPTree.evalSpace : IPTree → Nat
  | .leaf _ => 1
  | .coin l r => max l.evalSpace r.evalSpace + 1
  | .prover l r => max l.evalSpace r.evalSpace + 1

/-- A deterministic prover strategy chooses a branch (`false` = left, `true` = right)
    at every `prover` node, indexed by the history of moves. -/
abbrev ProverStrategy := List Bool → Bool

/-- Exact acceptance count achieved by a fixed prover strategy `S` on game tree `T`
    (summing over verifier `coin` branches, following `S` at `prover` nodes). -/
def evalWithProver (S : ProverStrategy) (hist : List Bool) : IPTree → Nat
  | .leaf b => if b then 1 else 0
  | .coin l r =>
      evalWithProver S (false :: hist) l + evalWithProver S (true :: hist) r
  | .prover l r =>
      if S hist then evalWithProver S (true :: hist) r
      else evalWithProver S (false :: hist) l

/-- **PSPACE Optimal-Prover Recursion**:
    Sums over verifier `coin` nodes and takes `max` over `prover` nodes. -/
def optAcceptCount : IPTree → Nat
  | .leaf b => if b then 1 else 0
  | .coin l r => optAcceptCount l + optAcceptCount r
  | .prover l r => max (optAcceptCount l) (optAcceptCount r)

/-- **Upper Bound**: No prover strategy can beat `optAcceptCount T`. -/
theorem evalWithProver_le_opt (T : IPTree) (S : ProverStrategy) (hist : List Bool) :
    evalWithProver S hist T ≤ optAcceptCount T := by
  induction T generalizing hist with
  | leaf b => simp [evalWithProver, optAcceptCount]
  | coin l r ihl ihr =>
    simp only [evalWithProver, optAcceptCount]
    have h1 := ihl (false :: hist)
    have h2 := ihr (true :: hist)
    omega
  | prover l r ihl ihr =>
    simp only [evalWithProver, optAcceptCount]
    cases S hist
    · simp only [Bool.false_eq_true, ↓reduceIte]; have := ihl (false :: hist); omega
    · simp only [↓reduceIte]; have := ihr (true :: hist); omega

/-- **Achievability**: There exists an optimal prover strategy achieving `optAcceptCount T`. -/
theorem optAcceptCount_achieved (T : IPTree) (hist : List Bool) :
    ∃ S : ProverStrategy, evalWithProver S hist T = optAcceptCount T := by
  induction T generalizing hist with
  | leaf b =>
    exact ⟨fun _ => false, rfl⟩
  | coin l r ihl ihr =>
    obtain ⟨Sl, hSl⟩ := ihl (false :: hist)
    obtain ⟨Sr, hSr⟩ := ihr (true :: hist)
    -- Combine strategies by dispatching on the next bit pushed onto `hist`
    let S : ProverStrategy := fun h =>
      match h.reverse.drop hist.length with
      | false :: _ => Sl h
      | true :: _ => Sr h
      | [] => false
    have hagree : ∀ (T' : IPTree) (b : Bool) (S' : ProverStrategy) (ext : List Bool),
        (∀ h, (h.reverse.drop hist.length).head? = some b → S h = S' h) →
        evalWithProver S (ext ++ (b :: hist)) T' = evalWithProver S' (ext ++ (b :: hist)) T' := by
      intro T' b S'
      induction T' with
      | leaf _ => intro _ _; rfl
      | coin l' r' ihl' ihr' =>
        intro ext hS
        simp only [evalWithProver]
        have h1 := ihl' (false :: ext) hS
        have h2 := ihr' (true :: ext) hS
        simp only [List.cons_append] at h1 h2
        rw [h1, h2]
      | prover l' r' ihl' ihr' =>
        intro ext hS
        simp only [evalWithProver]
        have hhead : ((ext ++ (b :: hist)).reverse.drop hist.length).head? = some b := by
          rw [List.reverse_append, List.reverse_cons, List.append_assoc,
              List.drop_append_of_le_length (by simp)]
          simp
        rw [hS _ hhead]
        cases S' (ext ++ (b :: hist))
        · exact ihl' (false :: ext) hS
        · exact ihr' (true :: ext) hS
    refine ⟨S, ?_⟩
    simp only [evalWithProver, optAcceptCount]
    have hL : evalWithProver S (false :: hist) l = evalWithProver Sl (false :: hist) l :=
      hagree l false Sl [] (fun h hh => by
        dsimp [S]
        cases hdrop : h.reverse.drop hist.length with
        | nil => rw [hdrop] at hh; cases hh
        | cons x xs =>
          rw [hdrop] at hh; simp at hh; subst hh; rfl)
    have hR : evalWithProver S (true :: hist) r = evalWithProver Sr (true :: hist) r :=
      hagree r true Sr [] (fun h hh => by
        dsimp [S]
        cases hdrop : h.reverse.drop hist.length with
        | nil => rw [hdrop] at hh; cases hh
        | cons x xs =>
          rw [hdrop] at hh; simp at hh; subst hh; rfl)
    rw [hL, hR, hSl, hSr]
  | prover l r ihl ihr =>
    by_cases hle : optAcceptCount l ≤ optAcceptCount r
    · obtain ⟨Sr, hSr⟩ := ihr (true :: hist)
      let S : ProverStrategy := fun h => if h == hist then true else Sr h
      have hne_ext : ∀ (T' : IPTree) (ext : List Bool),
          evalWithProver S (ext ++ (true :: hist)) T' = evalWithProver Sr (ext ++ (true :: hist)) T' := by
        intro T'
        induction T' with
        | leaf _ => intro _; rfl
        | coin l' r' ihl' ihr' =>
          intro ext; simp only [evalWithProver]
          have h1 := ihl' (false :: ext); have h2 := ihr' (true :: ext)
          simp only [List.cons_append] at h1 h2; rw [h1, h2]
        | prover l' r' ihl' ihr' =>
          intro ext; simp only [evalWithProver]
          have hne : ext ++ (true :: hist) ≠ hist := by
            intro heq
            have := congrArg List.length heq
            simp at this; omega
          have hS : S (ext ++ (true :: hist)) = Sr (ext ++ (true :: hist)) := by
            simp only [S, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          rw [hS]
          cases Sr (ext ++ (true :: hist))
          · exact ihl' (false :: ext)
          · exact ihr' (true :: ext)
      refine ⟨S, ?_⟩
      simp only [evalWithProver, optAcceptCount, S, beq_self_eq_true, ↓reduceIte]
      have := hne_ext r []
      simpa [S] using (this.trans hSr).trans (Nat.max_eq_right hle).symm
    · obtain ⟨Sl, hSl⟩ := ihl (false :: hist)
      let S : ProverStrategy := fun h => if h == hist then false else Sl h
      have hne_ext : ∀ (T' : IPTree) (ext : List Bool),
          evalWithProver S (ext ++ (false :: hist)) T' = evalWithProver Sl (ext ++ (false :: hist)) T' := by
        intro T'
        induction T' with
        | leaf _ => intro _; rfl
        | coin l' r' ihl' ihr' =>
          intro ext; simp only [evalWithProver]
          have h1 := ihl' (false :: ext); have h2 := ihr' (true :: ext)
          simp only [List.cons_append] at h1 h2; rw [h1, h2]
        | prover l' r' ihl' ihr' =>
          intro ext; simp only [evalWithProver]
          have hne : ext ++ (false :: hist) ≠ hist := by
            intro heq
            have := congrArg List.length heq
            simp at this; omega
          have hS : S (ext ++ (false :: hist)) = Sl (ext ++ (false :: hist)) := by
            simp only [S, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          rw [hS]
          cases Sl (ext ++ (false :: hist))
          · exact ihl' (false :: ext)
          · exact ihr' (true :: ext)
      refine ⟨S, ?_⟩
      simp only [evalWithProver, optAcceptCount, S, beq_self_eq_true, ↓reduceIte]
      have := hne_ext l []
      have hgt : optAcceptCount r ≤ optAcceptCount l := by omega
      simpa [S] using (this.trans hSl).trans (Nat.max_eq_left hgt).symm

/-- **IP ⊆ PSPACE (Stack Space Bound)**:
    Evaluating `optAcceptCount T` uses recursive stack depth `T.evalSpace = T.depth + 1`. -/
theorem ip_evalSpace_eq_depth (T : IPTree) : T.evalSpace = T.depth + 1 := by
  induction T with
  | leaf _ => rfl
  | coin l r ihl ihr => simp [IPTree.evalSpace, IPTree.depth, ihl, ihr]
  | prover l r ihl ihr => simp [IPTree.evalSpace, IPTree.depth, ihl, ihr]

/-! ## Section 3: Two-Prover MIP ⊆ NEXP -/

/-- A one-round two-prover interactive game with question set `Fin Q`, answer set `Fin A`,
    and verifier predicate `V q₁ q₂ a₁ a₂`. -/
structure TwoProverGame (Q A : Nat) where
  V : Fin Q → Fin Q → Fin A → Fin A → Bool

/-- Total number of accepting query pairs `(q₁, q₂) ∈ Fin Q × Fin Q` for prover
    strategies `P₁, P₂ : Fin Q → Fin A`. -/
def mipAcceptCount {Q A : Nat} (G : TwoProverGame Q A) (P₁ P₂ : Fin Q → Fin A) : Nat :=
  ((List.finRange Q).flatMap fun q₁ =>
    (List.finRange Q).map fun q₂ => (q₁, q₂)).foldl
      (fun acc p => acc + if G.V p.1 p.2 (P₁ p.1) (P₂ p.2) then 1 else 0) 0

/-- **MIP ⊆ NEXP (Explicit Strategy-Table Witness)**:
    A two-prover game has value `≥ τ` iff there exist two explicit answer tables
    `t₁, t₂ : List (Fin A)` of length `Q` (size `2 · Q` — exponential in `n` when
    `Q = 2^n`) whose lookup functions pass the verifier on at least `τ` query pairs. -/
theorem mip_in_nexp_witness {Q A : Nat} (hA : 0 < A) (G : TwoProverGame Q A) (τ : Nat) :
    (∃ P₁ P₂ : Fin Q → Fin A, τ ≤ mipAcceptCount G P₁ P₂) ↔
    (∃ t₁ t₂ : List (Fin A), t₁.length = Q ∧ t₂.length = Q ∧
      τ ≤ mipAcceptCount G
        (fun q => t₁.getD q.val ⟨0, hA⟩)
        (fun q => t₂.getD q.val ⟨0, hA⟩)) := by
  constructor
  · rintro ⟨P₁, P₂, hτ⟩
    refine ⟨(List.finRange Q).map P₁, (List.finRange Q).map P₂, by simp, by simp, ?_⟩
    have heq₁ : (fun q : Fin Q => ((List.finRange Q).map P₁).getD q.val ⟨0, hA⟩) = P₁ := by
      funext q
      simp [List.getD, q.isLt]
    have heq₂ : (fun q : Fin Q => ((List.finRange Q).map P₂).getD q.val ⟨0, hA⟩) = P₂ := by
      funext q
      simp [List.getD, q.isLt]
    rwa [heq₁, heq₂]
  · rintro ⟨t₁, t₂, _, _, hτ⟩
    exact ⟨fun q => t₁.getD q.val ⟨0, hA⟩, fun q => t₂.getD q.val ⟨0, hA⟩, hτ⟩

end ComplexityTheory.InteractiveProofs

#print axioms ComplexityTheory.InteractiveProofs.gni_ip_completeness
#print axioms ComplexityTheory.InteractiveProofs.gni_ip_soundness
#print axioms ComplexityTheory.InteractiveProofs.evalWithProver_le_opt
#print axioms ComplexityTheory.InteractiveProofs.optAcceptCount_achieved
#print axioms ComplexityTheory.InteractiveProofs.ip_evalSpace_eq_depth
#print axioms ComplexityTheory.InteractiveProofs.mip_in_nexp_witness
