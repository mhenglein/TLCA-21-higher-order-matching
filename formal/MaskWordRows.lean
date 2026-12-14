import MaskWordCheck
import CallSource

/-! The two given columns, the proposed long argument and the six targets. -/
namespace Matching.MaskWord

open CallSource

inductive Row where
  | gate | clean | start | last | plus | minus
  deriving DecidableEq

def tag : Fin 6 → Row := push .gate (push .clean (push .start
  (push .last (push .plus (push .minus Fin.elim0)))))

def num : Row → Fin 6
  | .gate => 0
  | .clean => 1
  | .start => 2
  | .last => 3
  | .plus => 4
  | .minus => 5

theorem tag_num (t : Row) : tag (num t) = t := by cases t <;> rfl

def demand : Row → B
  | .gate => a
  | _ => goal

def before : Row → U
  | .gate => fun _ => blank
  | .start => F
  | _ => id

def after : Row → U
  | .last => F
  | _ => id

def order {I : Type} (r : Row) (l : List I) := if r = .minus then l.reverse else l

variable {n m : Nat}

def run {I : Type} (t : Row) (x : I → U) (l : List I) (z : B) :=
  before t (play x (order t l) (after t z))

def G (m : Nat) (t : Row) : Word m := build (fun x => run t x (List.finRange m))

theorem act (t : Row) (x : Vec m) (z : B) :
    feed (G m t) x z = run t x (List.finRange m) z := congrFun (feed_build _ _) z

def H (n : Nat) : Row → Word n → B
  | .gate, _ => a
  | .clean, w => F (feed w (fun _ => id) a)
  | .start, w | .last, w => feed w (fun _ => id) a
  | .plus, w => feed w (fun _ => id) (check (List.finRange n) w)
  | .minus, w => check (List.finRange n).reverse w

theorem reverse_unique {I : Type} {l : List I} (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.mpr (List.Pairwise.imp (fun e => Ne.symm e) h)

theorem satisfies (n : Nat) (t : Row) : H n t (G n t) = demand t := by
  have u : G n .plus = pureWord (List.finRange n) := rfl
  have v : G n .minus = pureWord (List.finRange n).reverse := rfl
  cases t with
  | gate => rfl
  | clean => rw [H,act,run,neutral]; rfl
  | start => rw [H,act,run,neutral]; rfl
  | last => rw [H,act,run,neutral]; rfl
  | plus =>
    rw [H,act,run,neutral,u]
    exact (prints (List.nodup_finRange n) (fun _ m => m)).mpr rfl
  | minus =>
    rw [H,v]
    exact (prints (reverse_unique (List.nodup_finRange n)) (fun _ m => m)).mpr rfl

abbrev context (n m : Nat) : Ctx := [T n ⇒ O,T m]

def supply (n m : Nat) (t : Row) : Assignment M.Base (context n m)
  | _, .vz => H n t
  | _, .vs .vz => G m t
  | _, .vs (.vs i) => nomatch i

def env (n m : Nat) : Env M 6 (context n m) := fun j => supply n m (tag j)

def wanted (j : Fin 6) := demand (tag j)

def letters (j : Fin 6) : Code := if tag j = .gate then .con 1 else Star.goalCode

theorem read_wanted (j : Fin 6) : M.read (wanted j) 0 = some (letters j) := by
  unfold wanted letters
  cases tag j <;> rfl

theorem exact_wanted {z : B} {j : Fin 6} (e : M.read z 0 = some (letters j)) : z = wanted j := by
  rw [← read_wanted j] at e
  funext i
  rw [slot i]
  change Option.map Subtype.val (z ⟨0,_⟩) = Option.map Subtype.val (wanted j ⟨0,_⟩) at e
  cases h : z ⟨0,_⟩ <;> cases g : wanted j ⟨0,_⟩ <;> rw [h,g] at e
  · exact h.trans g.symm
  · cases e
  · cases e
  · rw [h,g]
    exact congrArg some (Subtype.ext (Option.some.inj e))

end Matching.MaskWord
