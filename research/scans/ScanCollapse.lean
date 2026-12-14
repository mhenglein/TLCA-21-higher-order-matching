import ScanEmbed

namespace Matching.Scan

abbrev N (_ : Nat) := Nat

def forget : Ty → GT
  | .atom _ => .o
  | a ⇒ b => .arr (forget a) (forget b)

theorem retract (b : GT) : forget (mono b) = b := by
  induction b with
  | o => rfl
  | arr a b l r => rw [mono,forget,l,r]

def index : {Γ : Ctx} → {a : Ty} → Var Γ a → GV (Γ.map forget) (forget a)
  | _, _, .vz => .z
  | _, _, .vs x => .s (index x)

def blank (g : List GT) : (b : GT) → GTm g b
  | .o => .a
  | .arr a b => .lam (blank (a :: g) b)

def zero : (a : Ty) → Val N a
  | .atom _ => (0 : Nat)
  | _ ⇒ b => fun _ => zero b

def atom (g : List GT) (a : Ty) (n : Nat) : GTm g (forget a) :=
  if h : a = D then
    if n = 1 then h.symm ▸ (GroundConversion.Term.c : GTm g (forget D)) else blank _ _
  else blank _ _

def constants : Constants N := fun a n =>
  if h : a = D then
    if n = 1 then h.symm ▸ (Nat.succ : Val N D) else zero _
  else zero _

def collapse : {Γ : Ctx} → {a : Ty} → Tm Γ a → GTm (Γ.map forget) (forget a)
  | _, _, .var x => .var (index x)
  | _, a, .con n => atom _ a n
  | _, _, .app f x => .app (collapse f) (collapse x)
  | _, _, .lam t => .lam (collapse t)

/-- At all types compare values, retaining ordinary equality on naturals.
In particular no semantic function is assumed to have a name. -/
def Same : (a : Ty) → (b : GT) → Val N a → GroundConversion.Val b → Prop
  | .atom _, .o, x, y => x = y
  | a ⇒ b, .arr c d, f, g => ∀ x y, Same a c x y → Same b d (f x) (g y)
  | .atom _, .arr _ _, _, _ => False
  | _ ⇒ _, .o, _, _ => False

variable {Γ : Ctx} {a : Ty} {g : List GT} {b : GT}

theorem base (p : GroundConversion.Env g) (a : Ty) :
    Same a (forget a) (zero a) (GroundConversion.ev (blank g _) p) := by
  induction a generalizing g with
  | atom => rfl
  | arr a b _ ih => exact fun _ y _ => ih (GroundConversion.ext y p)

theorem interpret (p : GroundConversion.Env g) (a : Ty) (n : Nat) :
    Same a (forget a) (constants a n) (GroundConversion.ev (atom g a n) p) := by
  by_cases h : a = D
  · subst a
    by_cases e : n = 1
    · subst n
      exact fun _ _ v => congrArg Nat.succ v
    · simp only [constants,atom,dite_true,e,↓reduceIte]
      exact base p _
  · simp only [constants,atom,h]
    exact base p _

end Matching.Scan
