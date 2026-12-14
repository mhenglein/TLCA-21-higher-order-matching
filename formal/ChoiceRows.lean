import Neutral
import Visibility

/-! A test may call its single input under binders, more than once,
and inside arguments of another such call. Other heads are rigid.
We compare answers by their ordinary untruncated normal codes. -/
namespace Matching.Choice

open Visibility (heads)

inductive Source (A : Ty) : Ty → Type
  | ask : Source A A
  | name {b : Ty} (s : Spine) : Source A b

abbrev Frame (A : Ty) (Γ : Ctx) := ∀ {b}, Var Γ b → Source A b

variable {A a b : Ty} {Γ : Ctx}

def val (x : Obj A) : {b : Ty} → Source A b → Obj b
  | _, .ask => x
  | b, .name s => (bridge b).up s

def ask : {b : Ty} → Source A b → Bool
  | _, .ask => true
  | _, .name _ => false

def data (e : Frame A Γ) (x : Obj A) : Assignment Tree Γ := fun j => val x (e j)

def extendBy (e : Frame A Γ) (n : Nat) : Frame A (a :: Γ)
  | _, .vz => .name (fun _ => .var n)
  | _, .vs i => e i

def observe (e : Frame A Γ) (t : Tm Γ a) (n : Nat) (x : Obj A) :=
  (bridge a).down (eval rigid (data e x) t) n

theorem observe_lam (e : Frame A Γ) (t : Tm (a :: Γ) b) (n : Nat) (x : Obj A) :
    observe e (.lam t) n x = .lam (observe (extendBy e n) t (n+1) x) := by
  have eq : @data A _ (extendBy (a := a) e n) x =
      @extend Γ a Tree ((bridge a).up (fun _ => .var n)) (data e x) := by
    funext _ j
    cases j <;> rfl
  simp only [observe,eq]; rfl

structure Row (A : Ty) where
  {Γ : Ctx}
  {a : Ty}
  env : Frame A Γ
  term : Tm Γ a
  level : Nat

def Row.read (r : Row A) (x : Obj A) := observe r.env r.term r.level x

def cost (x : Obj A) : List (Row A) → Nat
  | [] => 0
  | r :: rs => heads (r.read x) + cost x rs

def Same (x y : Obj A) (rs : List (Row A)) := ∀ r ∈ rs, r.read x = r.read y

theorem cost_append (x : Obj A) (rs ss : List (Row A)) :
    cost x (rs ++ ss) = cost x rs + cost x ss := by
  induction rs <;> simp_all [cost,Nat.add_assoc]

theorem same_append (x y : Obj A) (rs ss : List (Row A)) :
    Same x y (rs ++ ss) ↔ Same x y rs ∧ Same x y ss := by
  simp only [Same,List.mem_append,or_imp,forall_and]

def constant (s : Spine) : (a : Ty) → Obj a
  | .atom _ => s
  | .arr _ b => fun _ => constant s b

def Open (r : Row A) :=
  (∃ i, r.a = .atom i ∧ A.result = i) ∧
  ∀ s : Spine, r.read (constant s A) = s r.level

def Ready (rs : List (Row A)) := ∀ r ∈ rs, Open r

theorem ready_append {rs ss : List (Row A)} (u : Ready rs) (v : Ready ss) :
    Ready (rs ++ ss) :=
  fun _ h => (List.mem_append.mp h).elim (fun a => u _ a) (fun b => v _ b)

end Matching.Choice
