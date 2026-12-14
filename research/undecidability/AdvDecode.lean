import AdvQuote

/-! # Reading a typed problem from its code -/

/-! Executable decoding for the explicit matching-problem serialization. -/
namespace Matching.Adversary.Run.Print

open Matching
open Run
open Source
open Tree

abbrev Labels (Γ : Ctx) := ∀ {a}, Var Γ a → Nat

def labelEnv (l : Labels Γ) : Names Γ := fun i => name (l i)

def labelAdd (k : Nat) (l : Labels Γ) : Labels (a :: Γ)
  | _, .vz => k
  | _, .vs i => l i

def levels : {Γ : Ctx} → Nat → Labels Γ
  | [], _, _, i => nomatch i
  | _ :: _, k, _, .vz => k
  | _ :: _, k, _, .vs i => levels (k + 1) i

def readNat : Raw → Option Nat
  | .nil => some 0
  | .node .nil t => readNat t |>.map Nat.succ
  | _ => none

def readTy : Raw → Option Ty
  | .node .nil t => readNat t |>.map Ty.atom
  | .node a b => do
      let x ← readTy a
      let y ← readTy b
      pure (x ⇒ y)
  | .nil => none

def readTys : Raw → Option Ctx
  | .nil => some []
  | .node a r => do
      let x ← readTy a
      let xs ← readTys r
      pure (x :: xs)

def lookupLabel : {Γ : Ctx} → Labels Γ → Nat → Option (Σ a, Var Γ a)
  | [], _, _ => none
  | a :: _, l, k =>
      if l .vz = k then
        some ⟨a, .vz⟩
      else
        (lookupLabel (fun i => l (.vs i)) k).map (fun ⟨b, i⟩ => ⟨b, .vs i⟩)

def LabelGood {Γ : Ctx} (l : Labels Γ) (k : Nat) : Prop :=
  ∀ {a} (i : Var Γ a), l i < k ∧
    lookupLabel l (l i) = some ⟨a, i⟩

theorem labelAdd_good {Γ : Ctx} {a : Ty} {l : Labels Γ} {k : Nat}
    (h : LabelGood (Γ := Γ) l k) :
    LabelGood (Γ := a :: Γ) (labelAdd (a := a) k l) (k + 1) := by
  intro a i
  cases i with
  | vz => simp [labelAdd, lookupLabel]
  | vs i =>
      obtain ⟨bound, lookup⟩ := h i
      have bound' : l i < k := by simpa using bound
      have lookup' : lookupLabel l (l i) = some ⟨a, i⟩ := by simpa using lookup
      have hn : l i ≠ k := by omega
      have hn' : k ≠ l i := Ne.symm hn
      constructor
      · simp [labelAdd]
        omega
      · simp [labelAdd, lookupLabel, hn', lookup']

def applyRaw {Γ : Ctx} (f x : Σ a, Tm Γ a) : Option (Σ a, Tm Γ a) :=
  match f, x with
  | ⟨.arr a b, u⟩, ⟨a', v⟩ =>
      if h : a = a' then some ⟨b, .app u (h ▸ v)⟩ else none
  | _, _ => none

def treeSize : Raw → Nat
  | .nil => 0
  | .node a b => treeSize a + treeSize b + 1

def readRaw : {Γ : Ctx} → Labels Γ → Nat → (t : Raw) → Option (Σ a, Tm Γ a)
  | _, l, _, .node .nil t => do
      let n ← readNat t
      let ⟨a, i⟩ ← lookupLabel l n
      pure ⟨a, .var i⟩
  | _, l, k, .node tag body => do
      let q ← readNat tag
      match q, body with
      | 1, .node a i =>
          let x ← readTy a
          let n ← readNat i
          pure ⟨x, .con n⟩
      | 2, .node f x =>
          let u ← readRaw l k f
          let v ← readRaw l k x
          applyRaw u v
      | 3, .node a t =>
          let x ← readTy a
          let ⟨b, u⟩ ← readRaw (labelAdd k l) (k + 1) t
          pure ⟨x ⇒ b, .lam u⟩
      | _, _ => none
  | _, _, _, .nil => none
termination_by _ _ _ t => treeSize t
decreasing_by
  all_goals simp [treeSize] <;> omega

def readAt {Γ : Ctx} (l : Labels Γ) (k : Nat) (a : Ty) (t : Raw) : Option (Tm Γ a) := do
  let ⟨b, u⟩ ← readRaw l k t
  if h : b = a then
    pure (h ▸ u)
  else
    none

def read : Raw → Option Problem
  | .node us (.node r (.node lhs rhs)) => do
      let Γ ← readTys us
      let a ← readTy r
      let l ← readAt (levels (Γ := Γ) 0) Γ.length a lhs
      let rr ← readAt (levels (Γ := []) 0) 0 a rhs
      pure ⟨Γ, a, l, rr⟩
  | _ => none

theorem readNat_num (n : Nat) : readNat (num n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [num, readNat, ih]

theorem ty_ne_nil (a : Ty) : ty a ≠ .nil := by
  cases a <;> simp [ty]

theorem readTy_ty (a : Ty) : readTy (ty a) = some a := by
  induction a with
  | atom i => simp [ty, readTy, readNat_num]
  | arr a b iha ihb =>
      rw [ty, readTy]
      · simp [iha, ihb]
      · exact ty_ne_nil a

theorem readTys_cells (xs : Ctx) : readTys (cells ty xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [cells, readTys, readTy_ty, ih]

theorem env_levels {Γ : Ctx} (k : Nat) {a : Ty} (i : Var Γ a) :
    env k i = labelEnv (levels (Γ := Γ) k) i := by
  induction Γ generalizing k with
  | nil => cases i
  | cons b Γ ih =>
      cases i with
      | vz => rfl
      | vs i => exact ih (k := k + 1) i

theorem levels_tail_gt {Γ : Ctx} (k : Nat) {a : Ty} (i : Var Γ a) :
    k < levels (Γ := Γ) (k + 1) i := by
  induction Γ generalizing k with
  | nil => cases i
  | cons b Γ ih =>
      cases i with
      | vz => simp [levels]
      | vs i =>
          simpa [levels] using
            Nat.lt_trans (Nat.lt_succ_self k) (ih (k := k + 1) i)

theorem lookup_levels {Γ : Ctx} (k : Nat) {a : Ty} (i : Var Γ a) :
    lookupLabel (levels (Γ := Γ) k) (levels (Γ := Γ) k i) = some ⟨a, i⟩ := by
  induction Γ generalizing k with
  | nil => cases i
  | cons b Γ ih =>
      cases i with
      | vz => simp [levels, lookupLabel]
      | vs i =>
          have h := levels_tail_gt (Γ := Γ) (k := k) i
          have hn : k ≠ levels (Γ := Γ) (k + 1) i := by omega
          simp [levels, lookupLabel, hn, ih]

theorem levels_bound {Γ : Ctx} (k : Nat) {a : Ty} (i : Var Γ a) :
    levels (Γ := Γ) k i < Γ.length + k := by
  induction Γ generalizing k with
  | nil => cases i
  | cons b Γ ih =>
      cases i with
      | vz => simp [levels]
      | vs i =>
          have h := ih (k := k + 1) i
          simp [levels]
          omega

theorem levels_good (Γ : Ctx) (k : Nat) : LabelGood (levels (Γ := Γ) k) (Γ.length + k) := by
  intro a i
  exact ⟨levels_bound k i, lookup_levels k i⟩

theorem add_labelEnv {Γ : Ctx} (k : Nat) (l : Labels Γ)
    {a z : Ty} (i : Var (a :: Γ) z) :
    add (name k) (labelEnv l) i = labelEnv (labelAdd k l) i := by
  cases i <;> rfl

theorem applyRaw_app {Γ : Ctx} {a b : Ty}
    (f : Tm Γ (a ⇒ b)) (x : Tm Γ a) :
    applyRaw ⟨a ⇒ b, f⟩ ⟨a, x⟩ = some ⟨b, .app f x⟩ := by
  simp [applyRaw]

theorem readRaw_raw {Γ : Ctx} {a : Ty} (t : Tm Γ a)
    (l : Labels Γ) (k : Nat) (good : LabelGood l k) :
    readRaw l k (raw t (labelEnv l) k) = some ⟨a, t⟩ := by
  induction t generalizing k with
  | var i =>
      obtain ⟨_, lookup⟩ := good i
      simp [raw, labelEnv, name, readRaw, readNat_num, lookup]
  | con i =>
      simp only [raw, rigid]
      rw [readRaw]
      all_goals
        simp only [readNat, num]
        simp [readTy_ty, readNat_num]
  | app f x ihf ihx =>
      have hf := ihf l k good
      have hx := ihx l k good
      simp only [raw, app]
      rw [readRaw]
      all_goals
        simp only [readNat, num]
        simp [hf, hx, applyRaw_app]
  | @lam dom Δ cod t ih =>
      have good' : LabelGood (Γ := dom :: Δ) (labelAdd (a := dom) k l) (k + 1) :=
        labelAdd_good (Γ := Δ) (a := dom) (l := l) (k := k) good
      have body := ih (labelAdd k l) (k + 1) good'
      have envEq : @add Δ dom (name k) (labelEnv l) =
          @labelEnv (dom :: Δ) (labelAdd (a := dom) k l) := by
        funext b i
        exact add_labelEnv k l i
      simp only [raw, lam]
      rw [readRaw]
      all_goals
        simp only [readNat, num]
        simp [readTy_ty, envEq, body]

theorem readAt_raw {Γ : Ctx} {a : Ty} (t : Tm Γ a)
    (l : Labels Γ) (k : Nat) (good : LabelGood l k) :
    readAt l k a (raw t (labelEnv l) k) = some t := by
  simp [readAt, readRaw_raw t l k good]

theorem env_levels_eq {Γ : Ctx} (k : Nat) :
    @env Γ k = @labelEnv Γ (levels (Γ := Γ) k) := by
  funext a i
  exact env_levels k i

theorem read_encode (p : Problem) : read (encode p) = some p := by
  let Γ := p.unknowns
  let a := p.result
  have lhs_env : @env Γ 0 = @labelEnv Γ (levels (Γ := Γ) 0) := env_levels_eq 0
  have rhs_env : @env [] 0 = @labelEnv [] (levels (Γ := []) 0) := env_levels_eq 0
  have gl : ∀ {z : Ty} (i : Var Γ z),
      levels (Γ := Γ) 0 i < Γ.length ∧
        lookupLabel (levels (Γ := Γ) 0) (levels (Γ := Γ) 0 i) = some ⟨z, i⟩ := by
    intro z i
    exact ⟨by simpa using levels_bound 0 i, by simpa using lookup_levels 0 i⟩
  have gr : ∀ {z : Ty} (i : Var [] z),
      levels (Γ := []) 0 i < 0 ∧
        lookupLabel (levels (Γ := []) 0) (levels (Γ := []) 0 i) = some ⟨z, i⟩ := by
    intro z i
    cases i
  have hl := readAt_raw p.lhs (levels (Γ := Γ) 0) Γ.length gl
  have hr := readAt_raw p.rhs (levels (Γ := []) 0) 0 gr
  have hl' : readAt (levels (Γ := p.unknowns) 0) p.unknowns.length p.result
      (raw p.lhs (labelEnv (levels (Γ := p.unknowns) 0)) p.unknowns.length) =
      some p.lhs := by
    simpa [Γ] using hl
  simp [encode, read, closed, lhs_env, rhs_env, readTys_cells, readTy_ty, hl', hr]

theorem encode_injective : Function.Injective encode := by
  intro p q h
  have e := congrArg read h
  exact Option.some.inj (by simpa only [read_encode] using e)

def canonicalRead (t : Raw) : Option Problem := do
  let p ← read t
  if encode p = t then some p else none

theorem canonicalRead_encode (p : Problem) :
    canonicalRead (encode p) = some p := by
  simp [canonicalRead, read_encode]

end Matching.Adversary.Run.Print
