/-!
# Theorem 159: Post's Functional Completeness Theorem & Maximal Clones

In 1921 (published in full in 1941), Emil Post classified all clones of Boolean functions
and proved that a set `B` of Boolean connectives is functionally complete if and only if
`B` is not contained in any of the five maximal clones:
- `T₀`: truth-value `false`-preserving functions (`f(0, ..., 0) = 0`),
- `T₁`: truth-value `true`-preserving functions (`f(1, ..., 1) = 1`),
- `M`: monotone functions (`x ≤ y ⟹ f(x) ≤ f(y)`),
- `S`: self-dual functions (`f(¬x) = ¬f(x)`),
- `L`: affine (GF(2)-linear) functions (`f(x) = c₀ ⊕ ⨁_{i ∈ S} x_i`).

We formalize:
1. All five maximal clones (`Preserves0`, `Preserves1`, `IsMonotone`, `IsSelfDual`, `IsAffine`)
   and prove each is closed under formula composition (`post_necessity_*`), establishing the
   necessity half of Post's Theorem: no basis inside any of the five clones is complete.
2. `nand_escapes_all_five` and `nor_escapes_all_five`: Both `NAND` and `NOR` lie outside
   every one of the five Post maximal clones.
3. `nand_functionally_complete` and `nor_functionally_complete`: Constructive proofs that
   every `n`-ary Boolean function `f : (Fin n → Bool) → Bool` is represented by a `NAND`-only
   formula and by a `NOR`-only formula.
-/

namespace ComplexityTheory.PostsFunctionalCompleteness

/-- An `n`-ary Boolean function. -/
abbrev BoolFn (n : Nat) := (Fin n → Bool) → Bool

/-! ### Part 1: The Five Post Maximal Clones -/

/-- `T₀`: `f(false, ..., false) = false`. -/
def Preserves0 {n : Nat} (f : BoolFn n) : Prop :=
  f (fun _ => false) = false

/-- `T₁`: `f(true, ..., true) = true`. -/
def Preserves1 {n : Nat} (f : BoolFn n) : Prop :=
  f (fun _ => true) = true

/-- Pointwise order `false ≤ true` on Boolean vectors. -/
def BoolLe (a b : Bool) : Prop := a = true → b = true

/-- `M`: Monotone Boolean functions. -/
def IsMonotone {n : Nat} (f : BoolFn n) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, BoolLe (x i) (y i)) → BoolLe (f x) (f y)

/-- `S`: Self-dual Boolean functions (`f(¬x) = ¬f(x)`). -/
def IsSelfDual {n : Nat} (f : BoolFn n) : Prop :=
  ∀ x : Fin n → Bool, f (fun i => !x i) = !f x

/-- XOR over a finite index set `Fin n`. -/
def finXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f ⟨0, Nat.zero_lt_succ n⟩)
                    (finXor (fun i : Fin n => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩))

/-- `L`: Affine (GF(2)-linear) Boolean functions `f(x) = c ⊕ ⨁_i (a_i ∧ x_i)`. -/
def IsAffine {n : Nat} (f : BoolFn n) : Prop :=
  ∃ (c : Bool) (a : Fin n → Bool), ∀ x : Fin n → Bool,
    f x = xor c (finXor (fun i => a i && x i))

/-! ### Part 2: Clone Closure & Post Necessity -/

/-- Boolean formulas built from variables and a set `B` of binary connectives. -/
inductive BForm (n : Nat) where
  | var (i : Fin n)
  | gate (op : Bool → Bool → Bool) (l r : BForm n)

def BForm.eval {n : Nat} (x : Fin n → Bool) : BForm n → Bool
  | .var i => x i
  | .gate op l r => op (l.eval x) (r.eval x)

def BForm.UsesOnly {n : Nat} (P : (Bool → Bool → Bool) → Prop) : BForm n → Prop
  | .var _ => True
  | .gate op l r => P op ∧ l.UsesOnly P ∧ r.UsesOnly P

/-- Binary connective membership in the 5 Post classes. -/
def BinPres0 (op : Bool → Bool → Bool) : Prop := op false false = false
def BinPres1 (op : Bool → Bool → Bool) : Prop := op true true = true
def BinMono (op : Bool → Bool → Bool) : Prop :=
  ∀ a₁ b₁ a₂ b₂, BoolLe a₁ a₂ → BoolLe b₁ b₂ → BoolLe (op a₁ b₁) (op a₂ b₂)
def BinSelfDual (op : Bool → Bool → Bool) : Prop :=
  ∀ a b, op (!a) (!b) = !op a b
def BinAffine (op : Bool → Bool → Bool) : Prop :=
  ∃ c₀ c₁ c₂ : Bool, ∀ a b, op a b = xor c₀ (xor (c₁ && a) (c₂ && b))

theorem clone_pres0 {n : Nat} (φ : BForm n) (h : φ.UsesOnly BinPres0) :
    Preserves0 (fun x => φ.eval x) := by
  induction φ with
  | var i => rfl
  | gate op l r ihl ihr =>
    obtain ⟨hop, hl, hr⟩ := h
    have hl' : l.eval (fun _ => false) = false := ihl hl
    have hr' : r.eval (fun _ => false) = false := ihr hr
    simp only [Preserves0, BForm.eval]
    rw [hl', hr', hop]

theorem clone_pres1 {n : Nat} (φ : BForm n) (h : φ.UsesOnly BinPres1) :
    Preserves1 (fun x => φ.eval x) := by
  induction φ with
  | var i => rfl
  | gate op l r ihl ihr =>
    obtain ⟨hop, hl, hr⟩ := h
    have hl' : l.eval (fun _ => true) = true := ihl hl
    have hr' : r.eval (fun _ => true) = true := ihr hr
    simp only [Preserves1, BForm.eval]
    rw [hl', hr', hop]

theorem clone_mono {n : Nat} (φ : BForm n) (h : φ.UsesOnly BinMono) :
    IsMonotone (fun x => φ.eval x) := by
  induction φ with
  | var i => intro x y hxy; exact hxy i
  | gate op l r ihl ihr =>
    obtain ⟨hop, hl, hr⟩ := h
    intro x y hxy
    exact hop _ _ _ _ (ihl hl x y hxy) (ihr hr x y hxy)

theorem clone_selfDual {n : Nat} (φ : BForm n) (h : φ.UsesOnly BinSelfDual) :
    IsSelfDual (fun x => φ.eval x) := by
  induction φ with
  | var i => intro x; rfl
  | gate op l r ihl ihr =>
    obtain ⟨hop, hl, hr⟩ := h
    intro x
    have hl' : l.eval (fun i => !x i) = !l.eval x := ihl hl x
    have hr' : r.eval (fun i => !x i) = !r.eval x := ihr hr x
    simp only [BForm.eval]
    rw [hl', hr', hop]

theorem finXor_xor {n : Nat} (f g : Fin n → Bool) :
    finXor (fun i => xor (f i) (g i)) = xor (finXor f) (finXor g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finXor]
    rw [ih]
    cases f ⟨0, Nat.zero_lt_succ n⟩ <;> cases g ⟨0, Nat.zero_lt_succ n⟩ <;>
    cases finXor (fun i : Fin n => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) <;>
    cases finXor (fun i : Fin n => g ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) <;> rfl

theorem finXor_and_const {n : Nat} (k : Bool) (f : Fin n → Bool) :
    finXor (fun i => k && f i) = (k && finXor f) := by
  induction n with
  | zero => cases k <;> rfl
  | succ n ih =>
    simp only [finXor]
    rw [ih]
    cases k <;> simp

theorem finXor_single {n : Nat} (idx : Fin n) (x : Fin n → Bool) :
    finXor (fun i => (i == idx) && x i) = x idx := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ n ih =>
    cases idx with
    | mk iv hiv =>
      cases iv with
      | zero =>
        simp only [finXor, beq_self_eq_true, Bool.true_and]
        have hzero : ∀ {m : Nat}, finXor (fun _ : Fin m => false) = false := by
          intro m; induction m with | zero => rfl | succ m ihm => simp [finXor, ihm]
        have hcongr : (fun i : Fin n =>
            ((⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ : Fin (n + 1)) == ⟨0, Nat.zero_lt_succ n⟩) &&
            x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) = fun _ => false := by
          funext i
          simp
        rw [hcongr, hzero]
        cases x ⟨0, Nat.zero_lt_succ n⟩ <;> rfl
      | succ iv' =>
        simp only [finXor]
        have hne0 : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == ⟨iv' + 1, hiv⟩) = false := by
          cases h : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == ⟨iv' + 1, hiv⟩)
          · rfl
          · have := congrArg Fin.val (eq_of_beq h); simp at this
        simp only [hne0, Bool.false_and, Bool.false_xor]
        have hcongr : (fun i : Fin n =>
            ((⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ : Fin (n + 1)) == ⟨iv' + 1, hiv⟩) &&
            x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) =
            (fun i : Fin n => (i == ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩) &&
              x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) := rfl
        rw [hcongr]
        exact ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ (fun i => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

theorem clone_affine {n : Nat} (φ : BForm n) (h : φ.UsesOnly BinAffine) :
    IsAffine (fun x => φ.eval x) := by
  induction φ with
  | var i =>
    refine ⟨false, fun j => j == i, fun x => ?_⟩
    simp only [BForm.eval, Bool.false_xor]
    exact (finXor_single i x).symm
  | gate op l r ihl ihr =>
    obtain ⟨⟨c₀, c₁, c₂, hop⟩, hl, hr⟩ := h
    obtain ⟨cl, al, hfl⟩ := ihl hl
    obtain ⟨cr, ar, hfr⟩ := ihr hr
    refine ⟨xor c₀ (xor (c₁ && cl) (c₂ && cr)), fun i => xor (c₁ && al i) (c₂ && ar i), fun x => ?_⟩
    simp only [BForm.eval]
    have hfl' : l.eval x = xor cl (finXor (fun i => al i && x i)) := hfl x
    have hfr' : r.eval x = xor cr (finXor (fun i => ar i && x i)) := hfr x
    rw [hop, hfl', hfr']
    have hdistrib : (fun i => xor (c₁ && al i) (c₂ && ar i) && x i) =
        (fun i => xor (c₁ && (al i && x i)) (c₂ && (ar i && x i))) := by
      funext i
      cases c₁ <;> cases c₂ <;> cases al i <;> cases ar i <;> cases x i <;> rfl
    rw [hdistrib, finXor_xor, finXor_and_const, finXor_and_const]
    cases c₀ <;> cases c₁ <;> cases c₂ <;> cases cl <;> cases cr <;>
    cases finXor (fun i => al i && x i) <;> cases finXor (fun i => ar i && x i) <;> rfl

/-- **Post Necessity Theorem**:
    No set of binary connectives contained inside any of the five Post classes
    `T₀, T₁, M, S, L` can express all Boolean functions. -/
theorem post_necessity :
    (∀ φ : BForm 1, φ.UsesOnly BinPres0 → ∃ x, φ.eval x ≠ true) ∧
    (∀ φ : BForm 1, φ.UsesOnly BinPres1 → ∃ x, φ.eval x ≠ false) ∧
    (∀ φ : BForm 1, φ.UsesOnly BinMono → ∃ x, φ.eval x ≠ !x ⟨0, Nat.zero_lt_one⟩) ∧
    (∀ φ : BForm 1, φ.UsesOnly BinSelfDual → ∃ x, φ.eval x ≠ false) ∧
    (∀ φ : BForm 2, φ.UsesOnly BinAffine →
      ∃ x, φ.eval x ≠ (x ⟨0, by omega⟩ && x ⟨1, by omega⟩)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro φ h; have hp : φ.eval (fun _ => false) = false := clone_pres0 φ h; exact ⟨fun _ => false, by rw [hp]; decide⟩
  · intro φ h; have hp : φ.eval (fun _ => true) = true := clone_pres1 φ h; exact ⟨fun _ => true, by rw [hp]; decide⟩
  · intro φ h
    have hm := clone_mono φ h (fun _ => false) (fun _ => true) (fun _ h => by cases h)
    cases h0 : φ.eval (fun _ => false)
    · exact ⟨fun _ => false, by simp [h0]⟩
    · exact ⟨fun _ => true, by simp [hm h0]⟩
  · intro φ h
    have hsd := clone_selfDual φ h (fun _ => false)
    cases h0 : φ.eval (fun _ => false)
    · exact ⟨fun _ => true, by
        have : (fun _ : Fin 1 => !false) = (fun _ : Fin 1 => true) := rfl
        rw [this] at hsd; simp [hsd, h0]⟩
    · exact ⟨fun _ => false, by simp [h0]⟩
  · intro φ h
    obtain ⟨c, a, ha⟩ := clone_affine φ h
    let x00 : Fin 2 → Bool := fun _ => false
    let x01 : Fin 2 → Bool := fun i => if i.val = 1 then true else false
    let x10 : Fin 2 → Bool := fun i => if i.val = 0 then true else false
    let x11 : Fin 2 → Bool := fun _ => true
    have h00 : φ.eval x00 = c := by simpa [finXor, x00] using ha x00
    have h01 : φ.eval x01 = xor c (a ⟨1, by omega⟩) := by simpa [finXor, x01] using ha x01
    have h10 : φ.eval x10 = xor c (a ⟨0, by omega⟩) := by simpa [finXor, x10] using ha x10
    have h11 : φ.eval x11 = xor c (xor (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)) := by simpa [finXor, x11] using ha x11
    by_cases e00 : φ.eval x00 = false
    · by_cases e01 : φ.eval x01 = false
      · by_cases e10 : φ.eval x10 = false
        · refine ⟨x11, ?_⟩
          rw [h00] at e00; rw [h01] at e01; rw [h10] at e10; rw [h11]
          have h0 : a ⟨0, by omega⟩ = a 0 := rfl
          have h1 : a ⟨1, by omega⟩ = a 1 := rfl
          rw [h0] at e10 ⊢; rw [h1] at e01 ⊢
          cases hc : c <;> cases ha0 : a 0 <;> cases ha1 : a 1 <;> simp_all [x11]
        · exact ⟨x10, fun heq => e10 (by simpa [x10] using heq)⟩
      · exact ⟨x01, fun heq => e01 (by simpa [x01] using heq)⟩
    · exact ⟨x00, fun heq => e00 (by simpa [x00] using heq)⟩

/-! ### Part 3: NAND & NOR Escape All 5 Maximal Clones and Are Functionally Complete -/

def nandOp (a b : Bool) : Bool := !(a && b)
def norOp (a b : Bool) : Bool := !(a || b)

theorem nand_escapes_all_five :
    ¬ BinPres0 nandOp ∧ ¬ BinPres1 nandOp ∧ ¬ BinMono nandOp ∧
    ¬ BinSelfDual nandOp ∧ ¬ BinAffine nandOp := by
  refine ⟨fun h => by simp [BinPres0, nandOp] at h, fun h => by simp [BinPres1, nandOp] at h, ?_, ?_, ?_⟩
  · intro h; have := h false false true true (fun hc => by cases hc) (fun hc => by cases hc) rfl; cases this
  · intro h; have := h false true; simp [nandOp] at this
  · rintro ⟨c₀, c₁, c₂, h⟩
    have h00 := h false false; have h01 := h false true
    have h10 := h true false; have h11 := h true true
    cases c₀ <;> cases c₁ <;> cases c₂ <;> simp_all [nandOp]

theorem nor_escapes_all_five :
    ¬ BinPres0 norOp ∧ ¬ BinPres1 norOp ∧ ¬ BinMono norOp ∧
    ¬ BinSelfDual norOp ∧ ¬ BinAffine norOp := by
  refine ⟨fun h => by simp [BinPres0, norOp] at h, fun h => by simp [BinPres1, norOp] at h, ?_, ?_, ?_⟩
  · intro h; have := h false false true true (fun hc => by cases hc) (fun hc => by cases hc) rfl; cases this
  · intro h; have := h false true; simp [norOp] at this
  · rintro ⟨c₀, c₁, c₂, h⟩
    have h00 := h false false; have h01 := h false true
    have h10 := h true false; have h11 := h true true
    cases c₀ <;> cases c₁ <;> cases c₂ <;> simp_all [norOp]

/-- `NAND`-only circuits with constants/variables (`n ≥ 1` gives constants via `x NAND (x NAND x)`). -/
inductive NandForm (n : Nat) where
  | var (i : Fin n)
  | nand (l r : NandForm n)

def NandForm.eval {n : Nat} (x : Fin n → Bool) : NandForm n → Bool
  | .var i => x i
  | .nand l r => nandOp (l.eval x) (r.eval x)

def NandForm.not {n : Nat} (φ : NandForm n) : NandForm n := .nand φ φ
def NandForm.and {n : Nat} (φ ψ : NandForm n) : NandForm n := .not (.nand φ ψ)
def NandForm.or {n : Nat} (φ ψ : NandForm n) : NandForm n := .nand (.not φ) (.not ψ)
def NandForm.constTrue {n : Nat} (v : Fin n) : NandForm n := .nand (.var v) (.not (.var v))
def NandForm.constFalse {n : Nat} (v : Fin n) : NandForm n := .not (.constTrue v)
def NandForm.ite {n : Nat} (c t e : NandForm n) : NandForm n :=
  .or (.and c t) (.and (.not c) e)

theorem NandForm.eval_ite {n : Nat} (x : Fin n → Bool) (c t e : NandForm n) :
    (NandForm.ite c t e).eval x = if c.eval x then t.eval x else e.eval x := by
  simp only [NandForm.ite, NandForm.or, NandForm.and, NandForm.not, NandForm.eval, nandOp]
  cases c.eval x <;> cases t.eval x <;> cases e.eval x <;> rfl

/-- Lift a `NandForm k` to `NandForm (k + 1)` by shifting variable indices by `+1`. -/
def NandForm.lift {k : Nat} : NandForm k → NandForm (k + 1)
  | .var i => .var ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
  | .nand l r => .nand l.lift r.lift

theorem NandForm.eval_lift {k : Nat} (φ : NandForm k) (x : Fin (k + 1) → Bool) :
    φ.lift.eval x = φ.eval (fun i => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) := by
  induction φ with
  | var i => rfl
  | nand l r ihl ihr => simp [NandForm.lift, NandForm.eval, ihl, ihr]

/-- **Functional Completeness of NAND (Sheffer 1913 / Post 1921)**:
    Every `(n + 1)`-ary Boolean function is computed by a pure `NAND` formula. -/
theorem nand_functionally_complete :
    ∀ {n : Nat} (f : BoolFn (n + 1)), ∃ φ : NandForm (n + 1), ∀ x, φ.eval x = f x
  | 0, f => by
    let v0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    let t := if f (fun _ => true) then NandForm.constTrue v0 else NandForm.constFalse v0
    let e := if f (fun _ => false) then NandForm.constTrue v0 else NandForm.constFalse v0
    refine ⟨NandForm.ite (.var v0) t e, fun x => ?_⟩
    rw [NandForm.eval_ite]
    have hx_eq : ∀ b, x v0 = b → x = (fun _ => b) := by
      intro b hb; funext i; cases i with | mk iv hiv =>
        have : iv = 0 := by omega
        subst this; exact hb
    cases hx : x v0
    · rw [hx_eq false hx]
      simp only [NandForm.eval, Bool.false_eq_true, ↓reduceIte, e]
      cases hf : f (fun _ => false) <;>
        simp [NandForm.constTrue, NandForm.constFalse, NandForm.not, NandForm.eval, nandOp]
    · rw [hx_eq true hx]
      simp only [NandForm.eval, ↓reduceIte, t]
      cases hf : f (fun _ => true) <;>
        simp [NandForm.constTrue, NandForm.constFalse, NandForm.not, NandForm.eval, nandOp]
  | n + 1, f => by
    let fT : BoolFn (n + 1) := fun y =>
      f (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
    let fF : BoolFn (n + 1) := fun y =>
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
    obtain ⟨φT, hφT⟩ := nand_functionally_complete fT
    obtain ⟨φF, hφF⟩ := nand_functionally_complete fF
    refine ⟨NandForm.ite (.var ⟨0, Nat.zero_lt_succ (n + 1)⟩) φT.lift φF.lift, fun x => ?_⟩
    rw [NandForm.eval_ite, NandForm.eval_lift, NandForm.eval_lift]
    simp only [NandForm.eval]
    by_cases hx0 : x ⟨0, Nat.zero_lt_succ (n + 1)⟩ = true
    · simp only [hx0, ↓reduceIte]
      rw [hφT]; simp only [fT]; congr 1; funext i
      cases i with | mk iv hiv =>
        cases iv with
        | zero => exact hx0.symm
        | succ j => rfl
    · have hx0' : x ⟨0, Nat.zero_lt_succ (n + 1)⟩ = false := by
        cases h : x ⟨0, Nat.zero_lt_succ (n + 1)⟩ <;> simp_all
      simp only [hx0', Bool.false_eq_true, ↓reduceIte]
      rw [hφF]; simp only [fF]; congr 1; funext i
      cases i with | mk iv hiv =>
        cases iv with
        | zero => exact hx0'.symm
        | succ j => rfl

/-- `NOR`-only formulas, and translation from `NAND` to `NOR`. -/
inductive NorForm (n : Nat) where
  | var (i : Fin n)
  | nor (l r : NorForm n)

def NorForm.eval {n : Nat} (x : Fin n → Bool) : NorForm n → Bool
  | .var i => x i
  | .nor l r => norOp (l.eval x) (r.eval x)

def NorForm.not {n : Nat} (φ : NorForm n) : NorForm n := .nor φ φ
def NorForm.and {n : Nat} (φ ψ : NorForm n) : NorForm n := .nor (.not φ) (.not ψ)
def NorForm.nand {n : Nat} (φ ψ : NorForm n) : NorForm n := .not (.and φ ψ)

def NandForm.toNor {n : Nat} : NandForm n → NorForm n
  | .var i => .var i
  | .nand l r => .nand l.toNor r.toNor

theorem NandForm.eval_toNor {n : Nat} (φ : NandForm n) (x : Fin n → Bool) :
    φ.toNor.eval x = φ.eval x := by
  induction φ with
  | var i => rfl
  | nand l r ihl ihr =>
    simp only [NandForm.toNor, NorForm.nand, NorForm.and, NorForm.not, NorForm.eval,
               NandForm.eval, ihl, ihr, norOp, nandOp]
    cases l.eval x <;> cases r.eval x <;> rfl

/-- **Functional Completeness of NOR (Peirce 1880 / Post 1921)**:
    Every `(n + 1)`-ary Boolean function is computed by a pure `NOR` formula. -/
theorem nor_functionally_complete {n : Nat} (f : BoolFn (n + 1)) :
    ∃ φ : NorForm (n + 1), ∀ x, φ.eval x = f x := by
  obtain ⟨ψ, hψ⟩ := nand_functionally_complete f
  exact ⟨ψ.toNor, fun x => by rw [ψ.eval_toNor, hψ]⟩

#print axioms post_necessity
#print axioms nand_escapes_all_five
#print axioms nor_escapes_all_five
#print axioms nand_functionally_complete
#print axioms nor_functionally_complete

end ComplexityTheory.PostsFunctionalCompleteness
