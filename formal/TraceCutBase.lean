import ChoiceFamily
import Cellular

/-! A ground answer over Γ. A static trial supplies open terms
for Γ. They may themselves have any free variables. -/
namespace Matching.TraceCut

variable {a b : Ty} {Γ Δ : Ctx} {i : Nat}

structure Trial (Γ : Ctx) where
  {ctx : Ctx}
  give : Sub Γ ctx

def Trial.use (p : Trial Γ) {D : Nat → Type} (c : Constants D)
    (e : Assignment D p.ctx) : Assignment D Γ := fun x => eval c e (p.give x)

def Trial.actual (p : Trial Γ) : Assignment Tree Γ := p.use rigid reflectVars

def Trial.see (p : Trial Γ) (t : Tm Γ (.atom i)) : Spine := eval rigid p.actual t

theorem Trial.normal (p : Trial Γ) (t : Tm Γ (.atom i)) :
    nf (sub p.give t) = p.see t p.ctx.length := by
  rw [nf,eval_sub]; rfl

abbrev Word (_ : Nat) := List Nat
abbrev Tape := Val Word

def quiet : (a : Ty) → Tape a
  | .atom _ => []
  | .arr _ b => fun _ => quiet b

def mute : Constants Word := fun a _ => quiet a
def silent : Assignment Word Γ := fun {a} _ => quiet a

abbrev Unary (i : Nat) := .atom i ⇒ .atom i

inductive Key (i : Nat) (Γ : Ctx) : Ty → Type
  | ordinary {a : Ty} (j : Var Γ a) : Key i Γ a
  | tag (j : Nat) : Key i Γ (Unary i)

structure Marked (Γ : Ctx) (i : Nat) where
  {ctx : Ctx}
  key : ∀ {a}, Var ctx a → Key i Γ a
  body : Tm ctx (.atom i)

def read (p : Trial Γ) : {a : Ty} → Key i Γ a → Tape a
  | _, .ordinary j => p.use mute silent j
  | _, .tag j => List.cons j

def visits (p : Trial Γ) (t : Marked Γ i) : List Nat :=
  eval mute (fun x => read p (t.key x)) t.body

abbrev Paint := Nat → Spine → Spine

def effect (p : Trial Γ) (m : Paint) : {a : Ty} → Key i Γ a → Obj a
  | _, .ordinary j => p.actual j
  | _, .tag j => m j

def printed (p : Trial Γ) (t : Marked Γ i) (m : Paint) : Spine :=
  eval rigid (fun x => effect p m (t.key x)) t.body

end Matching.TraceCut
