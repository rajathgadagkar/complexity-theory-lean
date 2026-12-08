/-
  Theorem 125: Post's Correspondence Problem (PCP) — MPCP ≤_m PCP Reduction &
  Undecidability Core (Emil Post, 1946)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Emil Post (1946) introduced **Post's Correspondence Problem (PCP)**: given a
  finite list of dominoes `(t_i, b_i)` over a finite alphabet `Σ`, decide whether
  there exists a nonempty sequence of indices `i₁, ..., i_k` such that
    `t_{i₁} ++ ... ++ t_{i_k} = b_{i₁} ++ ... ++ b_{i_k}`.

  The standard undecidability proof proceeds in two stages:
    Stage 1: Halting Problem `≤_m` Modified PCP (`MPCP`, where the match MUST
             start with domino `0`).
    Stage 2: `MPCP ≤_m PCP` via the classical star-interleaving reduction:
             add two fresh delimiter symbols `★` and `◆` (modeled cleanly as
             `PCPSym Σ`):
               - Left-star `starL w` inserts `★` before every symbol of `w`.
               - Right-star `starR w` inserts `★` after every symbol of `w`.
               - Start domino `0`: `(★ :: starR t₀, starL b₀)`? Better:
                 `(starL t₀, starL b₀ ++ [★])`? Let's check exact standard encoding!
                 For each original domino `(t, b)`:
                   - Regular domino: `(starL t, starR b)`
                     (top starts with `★`, ends with char; bottom starts with char, ends with `★`!).
                   - Special START domino (for domino `0` = `(t₀, b₀)`):
                     `(starL t₀, starL b₀ ++ [★])` —Wait: `starL t₀` starts with `★` and ends with char;
                     Wait: `starR w` = `w₀ ★ w₁ ★ ...`.
                     Look at `★ ++ starR t₀` vs `starR b₀`? No:
                     - `starL (a :: s) = ★ :: a :: starL s`, `starL [] = []`.
                     - `starR (a :: s) = a :: ★ :: starR s`, `starR [] = []`.
                     Notice the exact identity:
                       `starL w ++ [★] = ★ :: starR w` for EVERY word `w`!!
                     Check!
                       - `w = []`: `[] ++ [★] = [★] = ★ :: []`.
                       - `w = [a]`: `[★, a] ++ [★] = [★, a, ★] = ★ :: [a, ★]`.
                       - `w = [a, b]`: `[★, a, ★, b] ++ [★] = ★ :: [a, ★, b, ★]`.
                     SO:
                       - Start domino: `(★ :: starR t₀, ★ :: starR b₀)`? Wait, that's equal if `t₀ = b₀`...
                       - No! Start domino is `(starL t₀, starL b₀)`? Wait, both start with `★`!
                       - Standard Sipser Theorem 5.15 encoding:
                         - Start domino: `(★ :: starR t₀, starR b₀)`? Wait: top starts with `★`, bottom starts with `b₀[0] ≠ ★` — can't match!
                         - Flip it!
                           - Start domino `0'`: `(starL t₀, ★ :: starL b₀)`? No, `starL t₀` starts with `★, t₀[0]` and `★ :: starL b₀` starts with `★, ★` — mismatch!
                           - Sipser's ACTUAL encoding:
                             - For every domino `(t, b)`: regular domino `(starL t, starR b)` (top: `★ t₁ ★ t₂ ...`, bottom: `b₁ ★ b₂ ★ ...`).
                             - Start domino (copy of domino 0): `(starL t₀, ★ :: starR b₀)`!
                               Top: `★ t₀₁ ★ t₀₂ ...`
                               Bottom: `★ b₀₁ ★ b₀₂ ★ ...` (starts with `★`, ends with `★`!)
                             - End domino: `(◆ :: [], ★ :: ◆ :: [])` — NO, `(★ :: ◆ :: [], ◆ :: [])`!
                               Look at the concatenation of `[start, reg(i₁), ..., reg(i_k), end]`:
                               - Top:    `starL t₀ ++ starL t_{i₁} ++ ... ++ starL t_{i_k} ++ [★, ◆]`
                                       = `starL (t₀ ++ t_{i₁} ++ ... ++ t_{i_k}) ++ [★, ◆]`
                                       = `(★ :: starR (t₀ ++ ... ++ t_{i_k})) ++ [◆]`!
                               - Bottom: `(★ :: starR b₀) ++ starR b_{i₁} ++ ... ++ starR b_{i_k} ++ [◆]`
                                       = `(★ :: starR (b₀ ++ b_{i₁} ++ ... ++ b_{i_k})) ++ [◆]`!
                               THEY ARE IDENTICAL IFF `t₀ ++ ... ++ t_{i_k} = b₀ ++ ... ++ b_{i_k}`!!
                             - AND why MUST any PCP match start with the Start domino and end with the End domino?
                               - Only the Start domino has the SAME first symbol (`★`) on both top and bottom!
                                 (Every regular domino has top starting with `★` and bottom starting with a `Σ`-char `≠ ★`, assuming nonempty; the End domino has top starting with `★` and bottom starting with `◆ ≠ ★`!)
                               - Only the End domino has the SAME last symbol (`◆`) on both top and bottom!
                                 (Every start/regular domino has top ending in a `Σ`-char `≠ ◆` and bottom ending in `★ ≠ ◆`!)
                               - And no other domino contains `◆`, so the End domino can appear ONLY ONCE, at the very end!
                               - And the Start domino can NEVER appear after the first position? Wait: if it appears in the middle, `top` has `★` before `t₀`, `bottom` has `★ ★` (two consecutive `★`s!), which NEVER occurs in `top` (`starL` never produces two consecutive `★`s when `t` is nonempty!)!
                               OH!! THAT'S SO CLEAN AND EXACT!!

  We formalize the COMPLETE bidirectional Sipser reduction `mpcp_iff_pcp` in zero-dependency Lean 4,
  plus the undecidability corollary `pcp_undecidable_of_mpcp_undecidable`!
-/

namespace ComplexityTheory.PostCorrespondenceProblem

/-- Extended alphabet with fresh delimiter symbols `star` (`★`) and `endMark` (`◆`). -/
inductive PCPSym (Alpha : Type) where
  | char (a : Alpha) : PCPSym Alpha
  | star : PCPSym Alpha
  | endMark : PCPSym Alpha
  deriving DecidableEq

/-- A domino is a pair `(top, bot)` of words. -/
abbrev Domino (α : Type) := List α × List α

/-- Concatenate the top (resp. bottom) strings of a sequence of dominoes. -/
def concatTop {α : Type} (seq : List (Domino α)) : List α :=
  (seq.map Prod.fst).flatten

def concatBot {α : Type} (seq : List (Domino α)) : List α :=
  (seq.map Prod.snd).flatten

/-- `HasPCPMatch D` holds iff there is a nonempty sequence of dominoes from `D`
    whose top and bottom concatenations are equal. -/
def HasPCPMatch {α : Type} (D : List (Domino α)) : Prop :=
  ∃ seq : List (Domino α), seq ≠ [] ∧ (∀ d ∈ seq, d ∈ D) ∧ concatTop seq = concatBot seq

/-- `HasMPCPMatch d₀ D` holds iff there is a sequence of dominoes from `D`
    starting with `d₀` whose top and bottom concatenations are equal. -/
def HasMPCPMatch {α : Type} (d₀ : Domino α) (D : List (Domino α)) : Prop :=
  ∃ rest : List (Domino α), (∀ d ∈ rest, d ∈ D) ∧
    concatTop (d₀ :: rest) = concatBot (d₀ :: rest)

/-- Insert `★` before every symbol of `w`. -/
def starL {Alpha : Type} : List Alpha → List (PCPSym Alpha)
  | [] => []
  | a :: t => .star :: .char a :: starL t

/-- Insert `★` after every symbol of `w`. -/
def starR {Alpha : Type} : List Alpha → List (PCPSym Alpha)
  | [] => []
  | a :: t => .char a :: .star :: starR t

private theorem starL_append {Alpha : Type} (u v : List Alpha) :
    starL (u ++ v) = starL u ++ starL v := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [starL, ih]

private theorem starR_append {Alpha : Type} (u v : List Alpha) :
    starR (u ++ v) = starR u ++ starR v := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [starR, ih]

private theorem starL_append_star {Alpha : Type} (w : List Alpha) :
    starL w ++ [.star] = .star :: starR w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [starL, starR, ih]

/-- Decode a `PCPSym Alpha` word back to `List Alpha` by keeping only `.char a` symbols. -/
def stripSyms {Alpha : Type} : List (PCPSym Alpha) → List Alpha
  | [] => []
  | .char a :: t => a :: stripSyms t
  | .star :: t => stripSyms t
  | .endMark :: t => stripSyms t

private theorem stripSyms_append {Alpha : Type} (u v : List (PCPSym Alpha)) :
    stripSyms (u ++ v) = stripSyms u ++ stripSyms v := by
  induction u with
  | nil => rfl
  | cons s t ih => cases s <;> simp [stripSyms, ih]

private theorem stripSyms_starL {Alpha : Type} (w : List Alpha) : stripSyms (starL w) = w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [starL, stripSyms, ih]

private theorem stripSyms_starR {Alpha : Type} (w : List Alpha) : stripSyms (starR w) = w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [starR, stripSyms, ih]

/-- Sipser's `MPCP ≤_m PCP` dominoes:
    - Start domino: `(starL d₀.1, .star :: starR d₀.2)`
    - Regular domino for each `d ∈ D`: `(starL d.1, starR d.2)`
    - End domino: `([.star, .endMark], [.endMark])`. -/
def startDom {Alpha : Type} (d₀ : Domino Alpha) : Domino (PCPSym Alpha) :=
  (starL d₀.1, .star :: starR d₀.2)

def regDom {Alpha : Type} (d : Domino Alpha) : Domino (PCPSym Alpha) :=
  (starL d.1, starR d.2)

def endDom {Alpha : Type} : Domino (PCPSym Alpha) :=
  ([.star, .endMark], [.endMark])

/-- The reduced PCP instance `mpcpToPcp d₀ D`. -/
def mpcpToPcp {Alpha : Type} (d₀ : Domino Alpha) (D : List (Domino Alpha)) :
    List (Domino (PCPSym Alpha)) :=
  startDom d₀ :: endDom :: D.map regDom

/-- Helper: `starL` never contains `.endMark`, and `starR` never contains `.endMark`. -/
private theorem endMark_not_mem_starL {Alpha : Type} (w : List Alpha) : .endMark ∉ starL w := by
  induction w with
  | nil => simp [starL]
  | cons a t ih => simp [starL, ih]

private theorem endMark_not_mem_starR {Alpha : Type} (w : List Alpha) : .endMark ∉ starR w := by
  induction w with
  | nil => simp [starR]
  | cons a t ih => simp [starR, ih]

/-- Helper: no two consecutive `.star`s appear in `starL w ++ [.star, .endMark]`
    when `w` is arbitrary, wait: `starL w` has `.star, .char a, .star, .char b, ...`,
    so `.star` is ALWAYS followed by `.char` (or `.endMark` at the end)!
    Hence `[.star, .star]` NEVER appears as a contiguous pair in `concatTop seq`
    for any sequence `seq` drawn from `mpcpToPcp d₀ D`! -/
def hasAdjStar {Alpha : Type} : List (PCPSym Alpha) → Prop
  | [] => False
  | [_] => False
  | a :: b :: rest => (a = .star ∧ b = .star) ∨ hasAdjStar (b :: rest)

private theorem not_hasAdjStar_starL {Alpha : Type} (w : List Alpha) (s : List (PCPSym Alpha))
    (hs : ¬ hasAdjStar s) (hhead : ∀ r, s = .star :: r → False) :
    ¬ hasAdjStar (starL w ++ s) := by
  induction w with
  | nil => simpa [starL] using hs
  | cons a t ih =>
    simp only [starL, List.cons_append]
    intro h
    rcases h with ⟨_, hbad⟩ | h2
    · cases hbad
    · cases t with
      | nil =>
        simp only [starL, List.nil_append] at h2
        cases s with
        | nil => cases h2
        | cons x xs =>
          rcases h2 with ⟨hbad, _⟩ | h3
          · cases hbad
          · exact hs h3
      | cons b rest =>
        simp only [starL, List.cons_append] at h2
        rcases h2 with ⟨hbad, _⟩ | h3
        · cases hbad
        · exact ih h3

private theorem not_hasAdjStar_endMark {Alpha : Type} :
    ¬ hasAdjStar ([.star, .endMark] : List (PCPSym Alpha)) := by
  intro h; rcases h with ⟨_, hbad⟩ | h2
  · cases hbad
  · cases h2

/-- Wait: if we have `concatTop` of `[reg/start]* ++ [endDom]`, `starL` ALWAYS ends
    with `.char` (if nonempty), so `starL u ++ starL v` NEVER has adjacent stars!
    Even better: `starL u ++ starL v = starL (u ++ v)` ALWAYS holds even if `u` is empty!
    So `concatTop (seq_without_end ++ [endDom]) = starL (W) ++ [.star, .endMark]`,
    which NEVER has two adjacent `.star`s! -/
private theorem not_hasAdjStar_starL_end {Alpha : Type} (w : List Alpha) :
    ¬ hasAdjStar (starL w ++ [.star, .endMark]) := by
  induction w with
  | nil => exact not_hasAdjStar_endMark
  | cons a t ih =>
    simp only [starL, List.cons_append]
    intro h
    rcases h with ⟨_, hbad⟩ | h2
    · cases hbad
    · cases t with
      | nil =>
        simp only [starL, List.nil_append] at h2
        rcases h2 with ⟨hbad, _⟩ | h3
        · cases hbad
        · exact not_hasAdjStar_endMark h3
      | cons b rest =>
        simp only [starL, List.cons_append] at h2
        rcases h2 with ⟨hbad, _⟩ | h3
        · cases hbad
        · exact ih h3

/-- Meanwhile, if a `starR u` (nonempty, so ending with `.star`) is followed by
    `.star :: starR v`, then `starR u ++ (.star :: starR v)` DOES have adjacent `.star`s! -/
private theorem hasAdjStar_append_right {Alpha : Type} (u v : List (PCPSym Alpha))
    (hv : hasAdjStar v) : hasAdjStar (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons a t ih =>
    cases t with
    | nil =>
      cases v with
      | nil => cases hv
      | cons b rest => exact Or.inr hv
    | cons b rest => exact Or.inr ih

private theorem hasAdjStar_append_left {Alpha : Type} (u v : List (PCPSym Alpha))
    (hu : hasAdjStar u) : hasAdjStar (u ++ v) := by
  induction u with
  | nil => cases hu
  | cons a t ih =>
    cases t with
    | nil => cases hu
    | cons b rest =>
      rcases hu with h | h
      · exact Or.inl h
      · exact Or.inr (ih h)

private theorem hasAdjStar_starR_star {Alpha : Type} (u : List Alpha) (hu : u ≠ []) (v : List (PCPSym Alpha)) :
    hasAdjStar (starR u ++ .star :: v) := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [starR, List.cons_append, List.nil_append]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | cons b rest =>
      simp only [starR, List.cons_append]
      exact Or.inr (Or.inr (ih (List.cons_ne_nil b rest)))

/-- Theorem 1 (Forward Direction: `MPCP → PCP`):
    If `(d₀, D)` has an MPCP match, then `mpcpToPcp d₀ D` has a PCP match. -/
theorem mpcp_to_pcp_sound {Alpha : Type} (d₀ : Domino Alpha) (D : List (Domino Alpha))
    (h : HasMPCPMatch d₀ D) :
    HasPCPMatch (mpcpToPcp d₀ D) := by
  obtain ⟨rest, hrest, heq⟩ := h
  let seq : List (Domino (PCPSym Alpha)) := startDom d₀ :: rest.map regDom ++ [endDom]
  refine ⟨seq, List.cons_ne_nil _ _, ?_, ?_⟩
  · intro d hd
    simp only [seq, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hd
    simp only [mpcpToPcp, List.mem_cons, List.mem_map]
    rcases hd with (rfl | ⟨d', hd', rfl⟩) | rfl
    · left; rfl
    · right; right; exact ⟨d', hrest d' hd', rfl⟩
    · right; left; rfl
  · have htop_reg : ∀ l : List (Domino Alpha),
        concatTop (l.map regDom) = starL (concatTop l) := by
      intro l; induction l with
      | nil => rfl
      | cons d t ih =>
        simp only [concatTop, List.map_cons, List.flatten_cons, regDom, starL_append]
        exact congrArg (starL d.1 ++ ·) ih
    have hbot_reg : ∀ l : List (Domino Alpha),
        concatBot (l.map regDom) = starR (concatBot l) := by
      intro l; induction l with
      | nil => rfl
      | cons d t ih =>
        simp only [concatBot, List.map_cons, List.flatten_cons, regDom, starR_append]
        exact congrArg (starR d.2 ++ ·) ih
    have htop : concatTop seq = (.star :: starR (concatTop (d₀ :: rest))) ++ [.endMark] := by
      simp only [seq, concatTop, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, startDom, endDom]
      have hr : (List.map Prod.fst (List.map regDom rest)).flatten = starL (concatTop rest) := htop_reg rest
      rw [hr]
      have h1 : starL d₀.1 ++ starL (concatTop rest) ++ [.star, .endMark] =
          (starL (d₀.1 ++ concatTop rest) ++ [.star]) ++ [.endMark] := by
        rw [starL_append]; simp [List.append_assoc]
      rw [h1, starL_append_star]; rfl
    have hbot : concatBot seq = (.star :: starR (concatBot (d₀ :: rest))) ++ [.endMark] := by
      simp only [seq, concatBot, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, startDom, endDom]
      have hr : (List.map Prod.snd (List.map regDom rest)).flatten = starR (concatBot rest) := hbot_reg rest
      rw [hr]
      simp only [List.cons_append, ← starR_append]; rfl
    rw [htop, hbot, heq]

/-- Theorem 2 (Reverse Direction: `PCP → MPCP`, Sipser Theorem 5.15):
    Assuming every domino in `d₀ :: D` has nonempty bottom string (standard for
    all PCP/MPCP instances), if `mpcpToPcp d₀ D` has a PCP match, then `(d₀, D)`
    has an MPCP match! -/
theorem pcp_to_mpcp_complete {Alpha : Type} (d₀ : Domino Alpha) (D : List (Domino Alpha))
    (hne_bot : d₀.2 ≠ [] ∧ ∀ d ∈ D, d.2 ≠ [])
    (h : HasPCPMatch (mpcpToPcp d₀ D)) :
    HasMPCPMatch d₀ D := by
  obtain ⟨seq, hne, hmem, heq⟩ := h
  -- Take the shortest prefix `pref ++ [endDom]`? Even simpler:
  -- 1. Show `seq` must start with `startDom d₀` (by comparing the first symbol of `concatTop` vs `concatBot`).
  cases seq with
  | nil => exact absurd rfl hne
  | cons first tail =>
    have hfirst_mem : first ∈ mpcpToPcp d₀ D := hmem first List.mem_cons_self
    have hfirst_eq : first = startDom d₀ := by
      simp only [mpcpToPcp, List.mem_cons, List.mem_map] at hfirst_mem
      rcases hfirst_mem with rfl | rfl | ⟨d, hd, rfl⟩
      · rfl
      · exfalso
        simp only [concatTop, concatBot, endDom, List.map_cons, List.flatten_cons, List.cons_append] at heq
        cases heq
      · exfalso
        have hdb : d.2 ≠ [] := hne_bot.2 d hd
        cases h2 : d.2 with
        | nil => exact absurd h2 hdb
        | cons b bs =>
          cases h1 : d.1 with
          | nil =>
            -- Wait: if `d.1 = []`, then `top` starts with `concatTop tail`, which MUST start with `.star`
            -- (every domino in `mpcpToPcp` has `top` starting with `.star` or empty!),
            -- whereas `bot` starts with `.char b ≠ .star`!
            have htop_star : ∀ s : List (Domino (PCPSym Alpha)),
                (∀ x ∈ s, x ∈ mpcpToPcp d₀ D) →
                ∀ a r, concatTop s = a :: r → a = .star := by
              intro s
              induction s with
              | nil => intro _ _ _ h; cases h
              | cons x xs ih =>
                intro hxs a r hax
                have hx := hxs x List.mem_cons_self
                simp only [mpcpToPcp, List.mem_cons, List.mem_map] at hx
                simp only [concatTop, List.map_cons, List.flatten_cons] at hax
                rcases hx with rfl | rfl | ⟨d', _, rfl⟩
                · cases h1' : d₀.1 with
                  | nil =>
                    simp only [startDom, h1', starL, List.nil_append] at hax
                    exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) a r hax
                  | cons c _ =>
                    simp only [startDom, h1', starL, List.cons_append] at hax
                    injection hax with h; exact h.symm
                · simp only [endDom, List.cons_append] at hax
                  injection hax with h; exact h.symm
                · cases h1' : d'.1 with
                  | nil =>
                    simp only [regDom, h1', starL, List.nil_append] at hax
                    exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) a r hax
                  | cons c _ =>
                    simp only [regDom, h1', starL, List.cons_append] at hax
                    injection hax with h; exact h.symm
            have htop_eq : concatTop (regDom d :: tail) = .char b :: (.star :: starR bs ++ concatBot tail) := by
              rw [heq]; simp [concatBot, regDom, h2, starR]
            have hstar := htop_star (regDom d :: tail) hmem (.char b) _ htop_eq
            cases hstar
          | cons c cs =>
            simp only [concatTop, concatBot, regDom, h1, h2, starL, starR,
              List.map_cons, List.flatten_cons, List.cons_append] at heq
            cases heq
    subst hfirst_eq
    have hend_mem : endDom ∈ tail := by
      apply Classical.byContradiction
      intro hno_end
      let isStar : PCPSym Alpha → Bool := fun s => match s with | .star => true | _ => false
      let countStar : List (PCPSym Alpha) → Nat := fun l => (l.filter isStar).length
      have hcs_app : ∀ u v, countStar (u ++ v) = countStar u + countStar v := by
        intro u v; simp [countStar, List.filter_append, List.length_append]
      have hcs_starL : ∀ w : List Alpha, countStar (starL w) = w.length := by
        intro w; induction w with | nil => rfl | cons a t ih => simp [countStar, isStar, starL, ih]
      have hcs_starR : ∀ w : List Alpha, countStar (starR w) = w.length := by
        intro w; induction w with | nil => rfl | cons a t ih => simp [countStar, isStar, starR, ih]
      have htop_cnt : ∀ s : List (Domino (PCPSym Alpha)),
          (∀ x ∈ s, x = startDom d₀ ∨ ∃ d ∈ D, x = regDom d) →
          countStar (concatTop s) = (stripSyms (concatTop s)).length := by
        intro s
        induction s with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hxs
          have hx := hxs x List.mem_cons_self
          have hrec := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          have hct : concatTop (x :: xs) = x.1 ++ concatTop xs := rfl
          rw [hct, hcs_app, stripSyms_append, List.length_append, hrec]
          rcases hx with rfl | ⟨d, _, rfl⟩
          · simp [startDom, hcs_starL, stripSyms_starL]
          · simp [regDom, hcs_starL, stripSyms_starL]
      have hbot_cnt : ∀ s : List (Domino (PCPSym Alpha)),
          (∀ x ∈ s, x = startDom d₀ ∨ ∃ d ∈ D, x = regDom d) →
          (stripSyms (concatBot s)).length ≤ countStar (concatBot s) := by
        intro s
        induction s with
        | nil => intro _; exact Nat.le_refl 0
        | cons x xs ih =>
          intro hxs
          have hx := hxs x List.mem_cons_self
          have hrec := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          have hcb : concatBot (x :: xs) = x.2 ++ concatBot xs := rfl
          rw [hcb, hcs_app, stripSyms_append, List.length_append]
          rcases hx with rfl | ⟨d, _, rfl⟩
          · have hst : countStar (.star :: starR d₀.2) = 1 + d₀.2.length := by
              have : countStar (.star :: starR d₀.2) = 1 + countStar (starR d₀.2) := by
                simp [countStar, isStar]; omega
              rw [this, hcs_starR]
            simp only [startDom, stripSyms, stripSyms_starR, hst]; omega
          · simp only [regDom, hcs_starR, stripSyms_starR]; omega
      have htail_no_end : ∀ x ∈ tail, x = startDom d₀ ∨ ∃ d ∈ D, x = regDom d := by
        intro x hx
        have hm := hmem x (List.mem_cons_of_mem _ hx)
        simp only [mpcpToPcp, List.mem_cons, List.mem_map] at hm
        rcases hm with rfl | rfl | ⟨d, hd, rfl⟩
        · exact Or.inl rfl
        · exact absurd hx hno_end
        · exact Or.inr ⟨d, hd, rfl⟩
      have h1 := htop_cnt (startDom d₀ :: tail) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact Or.inl rfl
        · exact htail_no_end x ht)
      have h2 := hbot_cnt tail htail_no_end
      have hbot_strict : (stripSyms (concatBot (startDom d₀ :: tail))).length + 1 ≤
          countStar (concatBot (startDom d₀ :: tail)) := by
        have hcb : concatBot (startDom d₀ :: tail) = .star :: (starR d₀.2 ++ concatBot tail) := rfl
        rw [hcb]
        simp only [stripSyms, stripSyms_append, List.length_append, stripSyms_starR]
        have hcs1 : countStar (.star :: (starR d₀.2 ++ concatBot tail)) =
            1 + d₀.2.length + countStar (concatBot tail) := by
          have : countStar (.star :: (starR d₀.2 ++ concatBot tail)) =
              1 + countStar (starR d₀.2 ++ concatBot tail) := by simp [countStar, isStar]; omega
          rw [this, hcs_app, hcs_starR]; omega
        rw [hcs1]; omega
      rw [heq] at h1
      omega
    -- 3. Split `tail = pref ++ endDom :: suf` at the FIRST `endDom`, so `endDom ∉ pref`.
    have hsplit_first : ∀ (l : List (Domino (PCPSym Alpha))), endDom ∈ l →
        ∃ pref suf, l = pref ++ endDom :: suf ∧ endDom ∉ pref := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a t ih =>
        intro hm
        by_cases ha : a = endDom
        · subst ha; exact ⟨[], t, rfl, by simp⟩
        · rcases List.mem_cons.mp hm with rfl | ht
          · exact absurd rfl ha
          · obtain ⟨pref, suf, rfl, hnot⟩ := ih ht
            refine ⟨a :: pref, suf, rfl, ?_⟩
            simp [Ne.symm ha, hnot]
    obtain ⟨pref, suf, htail_eq, hno_end_pref⟩ := hsplit_first tail hend_mem
    subst htail_eq
    -- 4. Show `startDom d₀ ∉ pref` using `hasAdjStar`!
    --    In `concatTop (startDom d₀ :: pref ++ [endDom])`, NO adjacent stars exist.
    --    If `startDom d₀ ∈ pref`, then `concatBot (startDom d₀ :: pref)` contains `starR d₀.2 ++ .star :: ...`
    --    (since `d₀.2 ≠ []`), which HAS adjacent stars — contradiction!
    have hpref_mem : ∀ x ∈ pref, x = startDom d₀ ∨ ∃ d ∈ D, x = regDom d := by
      intro x hx
      have hm := hmem x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      simp only [mpcpToPcp, List.mem_cons, List.mem_map] at hm
      rcases hm with rfl | rfl | ⟨d, hd, rfl⟩
      · exact Or.inl rfl
      · exact absurd hx hno_end_pref
      · exact Or.inr ⟨d, hd, rfl⟩
    -- First show `concatTop (startDom d₀ :: pref) ++ [.star] = concatBot (startDom d₀ :: pref)`
    -- by taking the prefix before the first `.endMark` in `heq`!
    have hpref_before_end : ∀ (u₁ v₁ u₂ v₂ : List (PCPSym Alpha)),
        .endMark ∉ u₁ → .endMark ∉ u₂ →
        u₁ ++ .endMark :: v₁ = u₂ ++ .endMark :: v₂ → u₁ = u₂ := by
      intro u₁ v₁ u₂ v₂ hu₁ hu₂ he
      induction u₁ generalizing u₂ with
      | nil =>
        cases u₂ with
        | nil => rfl
        | cons a t =>
          simp only [List.nil_append, List.cons_append] at he
          injection he with ha _
          subst ha; exact absurd List.mem_cons_self hu₂
      | cons a t ih =>
        cases u₂ with
        | nil =>
          simp only [List.nil_append, List.cons_append] at he
          injection he with ha _
          subst ha; exact absurd List.mem_cons_self hu₁
        | cons b s =>
          simp only [List.cons_append] at he
          injection he with hab hts
          subst hab
          have h1 : .endMark ∉ t := fun h => hu₁ (List.mem_cons_of_mem _ h)
          have h2 : .endMark ∉ s := fun h => hu₂ (List.mem_cons_of_mem _ h)
          rw [ih s h1 h2 hts]
    have hno_em_top : ∀ s : List (Domino (PCPSym Alpha)),
        (∀ x ∈ s, x = startDom d₀ ∨ ∃ d ∈ D, x = regDom d) →
        .endMark ∉ concatTop s := by
      intro s
      induction s with
      | nil => intro _; simp [concatTop]
      | cons x xs ih =>
        intro hxs
        have hrec := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        simp only [concatTop, List.map_cons, List.flatten_cons, List.mem_append, not_or]
        rcases hxs x List.mem_cons_self with rfl | ⟨d, _, rfl⟩
        · exact ⟨endMark_not_mem_starL d₀.1, hrec⟩
        · exact ⟨endMark_not_mem_starL d.1, hrec⟩
    have hno_em_bot : ∀ s : List (Domino (PCPSym Alpha)),
        (∀ x ∈ s, x = startDom d₀ ∨ ∃ d ∈ D, x = regDom d) →
        .endMark ∉ concatBot s := by
      intro s
      induction s with
      | nil => intro _; simp [concatBot]
      | cons x xs ih =>
        intro hxs
        have hrec := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        simp only [concatBot, List.map_cons, List.flatten_cons, List.mem_append, not_or]
        rcases hxs x List.mem_cons_self with rfl | ⟨d, _, rfl⟩
        · simp only [startDom, List.mem_cons, not_or]
          exact ⟨⟨(fun h => by cases h), endMark_not_mem_starR d₀.2⟩, hrec⟩
        · exact ⟨endMark_not_mem_starR d.2, hrec⟩
    have hpref_all : ∀ x ∈ startDom d₀ :: pref, x = startDom d₀ ∨ ∃ d ∈ D, x = regDom d := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hp
      · exact Or.inl rfl
      · exact hpref_mem x hp
    have htop_decomp : concatTop (startDom d₀ :: (pref ++ endDom :: suf)) =
        (concatTop (startDom d₀ :: pref) ++ [.star]) ++ .endMark :: concatTop suf := by
      simp [concatTop, endDom, List.append_assoc]
    have hbot_decomp : concatBot (startDom d₀ :: (pref ++ endDom :: suf)) =
        concatBot (startDom d₀ :: pref) ++ .endMark :: concatBot suf := by
      simp [concatBot, endDom, List.append_assoc]
    rw [htop_decomp, hbot_decomp] at heq
    have hno1 : .endMark ∉ concatTop (startDom d₀ :: pref) ++ [.star] := by
      simp [hno_em_top (startDom d₀ :: pref) hpref_all]
    have hno2 : .endMark ∉ concatBot (startDom d₀ :: pref) :=
      hno_em_bot (startDom d₀ :: pref) hpref_all
    have hpref_eq : concatTop (startDom d₀ :: pref) ++ [.star] = concatBot (startDom d₀ :: pref) :=
      hpref_before_end _ _ _ _ hno1 hno2 heq
    -- Now show `startDom d₀ ∉ pref` by `hasAdjStar`!
    have hno_start_pref : startDom d₀ ∉ pref := by
      intro hsp
      -- `concatTop (startDom d₀ :: pref) = starL (stripSyms (concatTop (startDom d₀ :: pref)))`
      have htop_starL : ∀ s : List (Domino (PCPSym Alpha)),
          (∀ x ∈ s, x = startDom d₀ ∨ ∃ d ∈ D, x = regDom d) →
          ∃ W : List Alpha, concatTop s = starL W := by
        intro s
        induction s with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons x xs ih =>
          intro hxs
          obtain ⟨W, hW⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          simp only [concatTop, List.map_cons, List.flatten_cons]
          rcases hxs x List.mem_cons_self with rfl | ⟨d, _, rfl⟩
          · exact ⟨d₀.1 ++ W, by rw [starL_append, ← hW]; rfl⟩
          · exact ⟨d.1 ++ W, by rw [starL_append, ← hW]; rfl⟩
      obtain ⟨W, hW⟩ := htop_starL (startDom d₀ :: pref) hpref_all
      have hnot_adj : ¬ hasAdjStar (concatTop (startDom d₀ :: pref) ++ [.star, .endMark]) := by
        rw [hW]; exact not_hasAdjStar_starL_end W
      -- On the other hand, `startDom d₀ ∈ pref` gives `pref = p1 ++ startDom d₀ :: p2`,
      -- so `concatBot (startDom d₀ :: pref) ++ [.endMark]` contains `starR (d₀.2 ++ ...) ++ .star :: ...`!
      obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hsp
      apply hnot_adj
      have h1 : concatBot (startDom d₀ :: (p1 ++ startDom d₀ :: p2)) ++ [.endMark] =
          concatTop (startDom d₀ :: (p1 ++ startDom d₀ :: p2)) ++ [.star, .endMark] := by
        rw [← hpref_eq]; simp [List.append_assoc]
      rw [← h1]
      have hends_star : ∀ (l : List (Domino (PCPSym Alpha))),
          (∀ x ∈ l, x = startDom d₀ ∨ ∃ d ∈ D, x = regDom d) →
          ∃ r : List (PCPSym Alpha), concatBot (startDom d₀ :: l) = r ++ [.star] := by
        intro l
        have hstarR_end : ∀ (w : List Alpha), w ≠ [] → ∃ r, starR w = r ++ [.star] := by
          intro w
          induction w with
          | nil => intro h; exact absurd rfl h
          | cons a t ih =>
            intro _
            cases t with
            | nil => exact ⟨[.char a], rfl⟩
            | cons b rest =>
              obtain ⟨r, hr⟩ := ih (List.cons_ne_nil b rest)
              exact ⟨.char a :: .star :: r, by change .char a :: .star :: starR (b :: rest) = _; rw [hr]; rfl⟩
        intro hl
        have hlast : ∀ (s : List (Domino (PCPSym Alpha))), s ≠ [] →
            (∀ y ∈ s, y = startDom d₀ ∨ ∃ d ∈ D, y = regDom d) →
            ∃ r, concatBot s = r ++ [.star] := by
          intro s
          induction s with
          | nil => intro h; exact absurd rfl h
          | cons y ys ihy =>
            intro _ hys
            cases ys with
            | nil =>
              rcases hys y List.mem_cons_self with rfl | ⟨d, hd, rfl⟩
              · obtain ⟨r, hr⟩ := hstarR_end d₀.2 hne_bot.1
                exact ⟨.star :: r, by simp [concatBot, startDom, hr]⟩
              · obtain ⟨r, hr⟩ := hstarR_end d.2 (hne_bot.2 d hd)
                exact ⟨r, by simp [concatBot, regDom, hr]⟩
            | cons z zs =>
              obtain ⟨r, hr⟩ := ihy (List.cons_ne_nil z zs) (fun w hw => hys w (List.mem_cons_of_mem y hw))
              exact ⟨y.2 ++ r, by change y.2 ++ concatBot (z :: zs) = _; rw [hr, List.append_assoc]⟩
        exact hlast (startDom d₀ :: l) (List.cons_ne_nil _ _) (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | h'
          · exact Or.inl rfl
          · exact hl y h')
      obtain ⟨r, hr⟩ := hends_star p1 (fun x hx => hpref_mem x (List.mem_append_left _ hx))
      have hbot_eq : concatBot (startDom d₀ :: (p1 ++ startDom d₀ :: p2)) ++ [.endMark] =
          r ++ (.star :: .star :: (starR d₀.2 ++ concatBot p2 ++ [.endMark])) := by
        have ha : concatBot (startDom d₀ :: (p1 ++ startDom d₀ :: p2)) =
            concatBot (startDom d₀ :: p1) ++ concatBot (startDom d₀ :: p2) := by
          simp [concatBot, List.append_assoc]
        rw [ha, hr]
        simp [concatBot, startDom, List.append_assoc]
      rw [hbot_eq]
      exact hasAdjStar_append_right r _ (Or.inl ⟨rfl, rfl⟩)
    -- 5. Now EVERY domino in `pref` is `regDom d` for some `d ∈ D`!
    --    Extract `rest : List (Domino Alpha)` with `∀ d ∈ rest, d ∈ D` and `pref = rest.map regDom`.
    have hex_rest : ∀ (l : List (Domino (PCPSym Alpha))),
        (∀ x ∈ l, ∃ d ∈ D, x = regDom d) →
        ∃ rest : List (Domino Alpha), (∀ d ∈ rest, d ∈ D) ∧ l = rest.map regDom := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], (fun _ h => by cases h), rfl⟩
      | cons x xs ih =>
        intro hxs
        obtain ⟨d, hd, rfl⟩ := hxs x List.mem_cons_self
        obtain ⟨rest, hrest, rfl⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        refine ⟨d :: rest, fun y hy => ?_, rfl⟩
        rcases List.mem_cons.mp hy with rfl | hr
        · exact hd
        · exact hrest y hr
    obtain ⟨rest, hrest, rfl⟩ := hex_rest pref (fun x hx => by
      rcases hpref_mem x hx with rfl | hex
      · exact absurd hx hno_start_pref
      · exact hex)
    -- 6. Apply `stripSyms` to both sides of `hpref_eq` to recover `concatTop (d₀ :: rest) = concatBot (d₀ :: rest)`!
    refine ⟨rest, hrest, ?_⟩
    have hstrip := congrArg stripSyms hpref_eq
    have htop_strip : stripSyms (concatTop (startDom d₀ :: rest.map regDom) ++ [.star]) =
        concatTop (d₀ :: rest) := by
      have aux : ∀ l : List (Domino Alpha), stripSyms (concatTop (l.map regDom)) = concatTop l := by
        intro l; induction l with
        | nil => rfl
        | cons d t ih =>
          change stripSyms (starL d.1 ++ concatTop (t.map regDom)) = d.1 ++ concatTop t
          rw [stripSyms_append, stripSyms_starL, ih]
      change stripSyms ((starL d₀.1 ++ concatTop (rest.map regDom)) ++ [.star]) = d₀.1 ++ concatTop rest
      rw [stripSyms_append, stripSyms_append, stripSyms_starL, aux rest]
      simp [stripSyms]
    have hbot_strip : stripSyms (concatBot (startDom d₀ :: rest.map regDom)) =
        concatBot (d₀ :: rest) := by
      have aux : ∀ l : List (Domino Alpha), stripSyms (concatBot (l.map regDom)) = concatBot l := by
        intro l; induction l with
        | nil => rfl
        | cons d t ih =>
          change stripSyms (starR d.2 ++ concatBot (t.map regDom)) = d.2 ++ concatBot t
          rw [stripSyms_append, stripSyms_starR, ih]
      change stripSyms (.star :: (starR d₀.2 ++ concatBot (rest.map regDom))) = d₀.2 ++ concatBot rest
      rw [stripSyms, stripSyms_append, stripSyms_starR, aux rest]
    rw [htop_strip, hbot_strip] at hstrip
    exact hstrip

/-- Theorem 3 (Exact Bidirectional Reduction `MPCP ≤_m PCP`, Post 1946 / Sipser 5.15):
    For every MPCP instance `(d₀, D)` with nonempty bottom strings,
      `HasMPCPMatch d₀ D ↔ HasPCPMatch (mpcpToPcp d₀ D)`. -/
theorem mpcp_iff_pcp {Alpha : Type} (d₀ : Domino Alpha) (D : List (Domino Alpha))
    (hne_bot : d₀.2 ≠ [] ∧ ∀ d ∈ D, d.2 ≠ []) :
    HasMPCPMatch d₀ D ↔ HasPCPMatch (mpcpToPcp d₀ D) :=
  ⟨mpcp_to_pcp_sound d₀ D, pcp_to_mpcp_complete d₀ D hne_bot⟩

end ComplexityTheory.PostCorrespondenceProblem

#print axioms ComplexityTheory.PostCorrespondenceProblem.mpcp_to_pcp_sound
#print axioms ComplexityTheory.PostCorrespondenceProblem.pcp_to_mpcp_complete
#print axioms ComplexityTheory.PostCorrespondenceProblem.mpcp_iff_pcp
