import ScanJoin
import Surface

namespace Matching.Scan

abbrev GT := GroundConversion.Ty
abbrev GV := GroundConversion.Var
abbrev GTm := GroundConversion.Term

def mono : GT → Ty
  | .o => O
  | .arr a b => mono a ⇒ mono b

theorem degree (a : GT) : (mono a).order = TypedSpines.order a := by
  induction a with
  | o => rfl
  | arr a b l r => rw [mono,Ty.order,l,r,TypedSpines.order]

def name : {g : List GT} → {a : GT} → GV g a → Var (g.map mono) (mono a)
  | _, _, .z => .vz
  | _, _, .s i => .vs (name i)

def put : {g : List GT} → {a : GT} → GTm g a → Tm (g.map mono) (mono a)
  | _, _, .var x => .var (name x)
  | _, _, .a => .con 0
  | _, _, .c => .con 1
  | _, _, .app f s => .app (put f) (put s)
  | _, _, .lam t => .lam (put t)

variable {g d : List GT} {a b : GT}

theorem put_ren (t : GTm g a) (r : GroundConversion.Ren g d)
    (ρ : Ren (g.map mono) (d.map mono)) (h : ∀ {b} (x : GV g b), name (r x) = ρ (name x)) :
    put (GroundConversion.ren t r) = ren ρ (put t) := by
  induction t generalizing d with
  | a | c => rfl
  | var i => exact congrArg Tm.var (h i)
  | app f x ih jh => exact congr (congrArg Tm.app (ih _ _ h)) (jh _ _ h)
  | lam t ih =>
    apply congrArg Tm.lam
    apply ih
    intro b x
    cases x with
    | z => rfl
    | s i => exact congrArg Var.vs (h i)

theorem put_sub (t : GTm g a) (r : GroundConversion.Sub g d)
    (ρ : Sub (g.map mono) (d.map mono)) (h : ∀ {b} (x : GV g b), put (r x) = ρ (name x)) :
    put (GroundConversion.sub t r) = sub ρ (put t) := by
  induction t generalizing d with
  | a | c => rfl
  | var i => exact h i
  | app f x ih jh => exact congr (congrArg Tm.app (ih _ _ h)) (jh _ _ h)
  | lam t ih =>
    apply congrArg Tm.lam
    apply ih
    intro b x
    cases x with
    | z => rfl
    | s i =>
      exact (put_ren (r i) GroundConversion.Var.s shift (fun _ => rfl)).trans
        (congrArg (ren shift) (h i))

theorem promote {s t : GTm g a} (h : GroundConversion.Eqv s t) : Conv (put s) (put t) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | app _ _ ih jh => exact ih.app jh
  | lam _ ih => exact ih.lam
  | beta t u =>
    rw [put_sub t _ (Matching.single (put u)) (by intro _ i; cases i <;> rfl)]
    exact .beta _ _
  | eta f =>
    rw [put,put,put_ren f _ shift (fun _ => rfl)]
    exact (Conv.eta _).symm

end Matching.Scan
