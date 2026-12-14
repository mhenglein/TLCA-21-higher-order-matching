import RelayBounds

/-! A plan for the calls made by an erased argument. At a call
exactly the first k branches are used. Each argument binds one
ground variable, indexed by its level. -/
namespace Matching.Relay

open Profile (Callback)
open Star (U)

inductive Plan where
  | dead
  | param (d : Nat)
  | call (sons : Nat → Plan)

abbrev Const (α : Type) (_ : Nat) := α
abbrev child (l : Path) (j : Nat) := l ++ [j]
abbrev Calls (i k : Nat) := Path → Point (Callback i k)

def put {α : Type} (e : Nat → α) (d : Nat) (x : α) (j : Nat) :=
  if j = d then x else e j

def play {α : Type} (i k : Nat) (w : Path → Val (Const α) (Callback i k)) (off : α) :
    Plan → Path → Nat → (Nat → α) → α
  | .dead, _, _, _ => off
  | .param j, _, _, e => e j
  | .call b, l, d, e => supply (D := Const α) i k (w l) (fun j x =>
      play i k w off (b j) (child l j) (d+1) (put e d x))

variable {i k : Nat}

def visit (w : Calls i k) (t : Plan) (l : Path) (d : Nat) (e : Nat → Cell) : Cell :=
  ⟨play i k (fun p => (w p).1) hole.1 t l d (fun j => (e j).1),
   play i k (fun p => (w p).2) hole.2 t l d (fun j => (e j).2)⟩

def branch (w : Calls i k) (t : Plan) (l : Path) (d : Nat) (e : Nat → Cell) :
    Point (U i) :=
  ⟨fun x => play i k (fun p => (w p).1) hole.1 t l (d+1) (put (fun j => (e j).1) d x),
   fun x => play i k (fun p => (w p).2) hole.2 t l (d+1) (put (fun j => (e j).2) d x)⟩

def kids (w : Calls i k) (b : Nat → Plan) (l : Path) (d : Nat) (e : Nat → Cell) :=
  fun j => branch w (b j) (child l j) d e

theorem at_call (w : Calls i k) (b : Nat → Plan) (l : Path) (d : Nat) (e : Nat → Cell) :
    visit w (.call b) l d e = feed i k (w l) (kids w b l d e) := by
  rw [visit,play,play]
  rfl

theorem at_branch (w : Calls i k) (t : Plan) (l : Path) (d : Nat) (e : Nat → Cell) (x : Cell) :
    unary (branch w t l d e) x = visit w t l (d+1) (put e d x) := by
  have a : (fun j => (put e d x j).1) = put (fun j => (e j).1) d x.1 := by
    funext j; simp [put,apply_ite Prod.fst]
  have b : (fun j => (put e d x j).2) = put (fun j => (e j).2) d x.2 := by
    funext j; simp [put,apply_ite Prod.snd]
  rw [visit,a,b]; rfl

theorem at_kid (w : Calls i k) (b : Nat → Plan) (l : Path) (d : Nat) (e : Nat → Cell)
    (j : Nat) (x : Cell) :
    unary (kids w b l d e j) x = visit w (b j) (child l j) (d+1) (put e d x) :=
  at_branch _ _ _ _ _ _

abbrev clearEnv : Nat → Cell := fun _ => hole

theorem put_hole (d : Nat) : put clearEnv d hole = clearEnv := by
  funext j; simp [put,clearEnv]

end Matching.Relay
