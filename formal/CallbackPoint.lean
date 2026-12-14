import CallbackTie
import Normal

/-! Two observations in parallel. Shape counts applications.
The second component retains the complete ordinary readback,
for every interpretation of the new ground and unary names. -/
namespace Matching.Callback

abbrev Paper (_ : Nat) := Shape
abbrev V := Val Paper

structure Supply where
  ground : Nat → Spine
  unary : Nat → Spine → Spine

abbrev Point (a : Ty) := V a × (Supply → Obj a)
abbrev Cell := Shape × (Supply → Spine)
abbrev Unary := (Shape → Shape) × (Supply → Spine → Spine)
abbrev Query := ((Shape → Shape) → Shape) × (Supply → (Spine → Spine) → Spine)

abbrev O (i : Nat) := Ty.atom i
abbrev D (i : Nat) := O i ⇒ O i
abbrev K (i : Nat) := D i ⇒ O i

variable {a b : Ty}

def ap (f : Point (a ⇒ b)) (u : Point a) : Point b :=
  ⟨f.1 u.1, fun s => f.2 s (u.2 s)⟩

def run (f : Unary) (u : Cell) : Cell := ⟨f.1 u.1, fun s => f.2 s (u.2 s)⟩
def ask (m : Query) (f : Unary) : Cell := ⟨m.1 f.1, fun s => m.2 s (f.2 s)⟩

def dot (n : Nat) : Cell := ⟨.hole n,fun s => s.ground n⟩
def fresh (n : Nat) : Unary := ⟨.mark n,fun s => s.unary n⟩
def reset (u : Cell) : Unary := ⟨fun _ => u.1,fun s _ => u.2 s⟩
def identity : Unary := ⟨id,fun _ => id⟩
def plain (z : Spine) : Cell := ⟨.name,fun _ => z⟩

def attach (b : Bool) (a : Ty) (x y : Cell) : Cell :=
  ⟨.app b x.1 y.1,fun s n => .app a (x.2 s n) (y.2 s n)⟩

def wrap (x : Nat → Cell) : Cell :=
  ⟨.lam (x 0).1,fun s n => .lam ((x n).2 s (n+1))⟩

structure View (a : Ty) where
  up : Bool → Shape → V a
  down : V a → Shape

def view : (a : Ty) → View a
  | .atom _ => ⟨fun _ x => x,fun x => x⟩
  | a ⇒ b =>
    let l := view a
    let r := view b
    ⟨fun c x u => r.up c (.app c x (l.down u)),
      fun f => .lam (r.down (f (l.up false .name)))⟩

def up (a : Ty) (c : Bool) (z : Cell) : Point a :=
  ⟨(view a).up c z.1,fun s => (bridge a).up (z.2 s)⟩

def down (a : Ty) (x : Point a) : Cell :=
  ⟨(view a).down x.1,fun s => (bridge a).down (x.2 s)⟩

def probe (a : Ty) (n : Nat) := up a false (plain (fun _ => .var n))

theorem ap_up (c : Bool) (z : Cell) (u : Point a) :
    ap (up (a ⇒ b) c z) u = up b c (attach c a z (down a u)) := rfl

theorem down_ap (x : Point (a ⇒ b)) :
    down _ x = wrap (fun n => down b (ap x (probe a n))) := rfl

theorem down_constant (x : Point (a ⇒ b)) (n : Nat) :
    (down b (ap x (probe a n))).1 = (down b (ap x (probe a 0))).1 := rfl

theorem eta_unary {f g : Unary} (h : ∀ x, run f x = run g x) : f = g := by
  apply Prod.ext
  · funext t
    exact congrArg Prod.fst (h ⟨t,fun _ => fun _ => .con 0⟩)
  · funext s x
    exact congrFun (congrArg Prod.snd (h ⟨.name,fun _ => x⟩)) s

end Matching.Callback
