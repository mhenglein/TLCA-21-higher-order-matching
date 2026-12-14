import ProfileBound
import Uniform

/-! Keep an origin label on every head of an unclipped normal form.
A blank anywhere in the result makes the observation fail. -/
namespace Matching.Relay

abbrev Path := List Nat
abbrev Ink := List Path
abbrev Paint := Ink → Ink
abbrev clear : Paint := List.tail
abbrev mark (p : Path) : Paint := List.cons p

structure Print where
  first : Ink
  rest : List Ink

abbrev Out := Option Print
abbrev Paper (_ : Nat) := Out
abbrev V := Val Paper
abbrev Point (a : Ty) := V a × Obj a
abbrev Image (a : Ty) := Paint → Point a
abbrev Cell := Out × Spine
abbrev dot (l : Ink) : Print := ⟨l,[]⟩

def Print.inks (x : Print) := x.first :: x.rest
def Print.size (x : Print) := x.inks.length
def Print.wash (x : Print) : Print := ⟨clear x.first,x.rest.map clear⟩
def Print.join (x y : Print) : Print := ⟨x.first,x.rest ++ y.inks⟩

def combine : Out → Out → Out
  | some x, some y => some (x.join y)
  | _, _ => none

variable (x y : Print)

theorem Print.pos : 1 ≤ x.size := Nat.le_add_left _ _
theorem Print.mem : x.first ∈ x.inks := List.mem_cons_self
theorem Print.inks_join : (x.join y).inks = x.inks ++ y.inks := rfl
theorem Print.size_join : (x.join y).size = x.size + y.size := by
  rw [size,size,size,inks_join,List.length_append]
theorem Print.size_wash : x.wash.size = x.size := by simp [size,inks,wash]
theorem Print.inks_wash : x.wash.inks = x.inks.map clear := rfl
theorem Print.wash_join : (x.join y).wash = x.wash.join y.wash := by
  simp [wash,join,inks,List.map_append]

structure View (a : Ty) where
  up : Out → V a
  down : V a → Out

def view : (a : Ty) → View a
  | .atom _ => ⟨id,id⟩
  | .arr a b =>
    let A := view a
    let B := view b
    ⟨fun s v => B.up (combine s (A.down v)),
     fun f => B.down (f (A.up (some (dot []))))⟩

def up (a : Ty) (s : Cell) : Point a := ⟨(view a).up s.1,(bridge a).up s.2⟩
def down (a : Ty) (s : Point a) : Cell := ⟨(view a).down s.1,(bridge a).down s.2⟩

variable {a b : Ty}

def applyAt (f : Point (a ⇒ b)) (u : Point a) : Point b := ⟨f.1 u.1,f.2 u.2⟩
def use (f : Image (a ⇒ b)) (u : Image a) : Image b := fun p => applyAt (f p) (u p)
def attach (s : Cell) (a : Ty) (t : Cell) : Cell :=
  ⟨combine s.1 t.1,fun n => .app a (s.2 n) (t.2 n)⟩

/-- Internal names share the empty ink. In the second interpretation
the same probe has its actual level. -/
def probe (a : Ty) (n : Nat) : Point a :=
  up a (some (dot []),fun _ => .var n)

def wrap (s : Nat → Cell) : Cell :=
  ⟨(s 0).1,fun n => .lam ((s n).2 (n+1))⟩

theorem apply_up (s : Cell) (v : Point a) :
    applyAt (up (a ⇒ b) s) v = up b (attach s a (down a v)) := rfl

theorem down_apply (v : Point (a ⇒ b)) :
    down (a ⇒ b) v = wrap (fun n => down b (applyAt v (probe a n))) := rfl

theorem probe_fst (v : Point (a ⇒ b)) (n : Nat) :
    (down b (applyAt v (probe a n))).1 = (down (a ⇒ b) v).1 := rfl

end Matching.Relay
