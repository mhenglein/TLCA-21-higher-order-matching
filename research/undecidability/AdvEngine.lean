import AdvSyntaxAnswer

/-! Each operation calls its callback on a finite list of pairs.
It starts with the two ghost arguments and ends with all answers
available at once. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
abbrev ChildFn (d : Nat) := Model (Child (Box d))
abbrev Both (d : Nat) := Fin d × Fin d

variable {B : Board (Fin d)} {P : Palette (Fin d)} {w : Mode (Fin d)} {g : Fin d}

def put (u : Both d → X) (i : Both d) (x : X) : Both d → X :=
  fun j => if j = i then x else u j

def walk (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (g : Fin d)
    (a : Act) (s t : State d) (h : ChildFn d) (k : Model Obs) :
    List (Both d) → Replies d → Model Ans
  | [], u => k (join B P w g a s t u)
  | i :: l, u => h (token w i.1) (token w i.2)
      (fun x => walk B P w g a s t h k l (put u i x))

def action (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (g : Fin d)
    (a : Act) : Model (Step (Box d)) :=
  fun s t h k => walk B P w g a s t h k ((g,g) :: P.pairs) (fun _ => id)

theorem completes (a : Act) (s t : State d) (h : ChildFn d) (k : Model Obs) (v : Replies d)
    (p : ∀ i (c : Model Obs), h (token w i.1) (token w i.2) c = c (v i))
    (l : List (Both d)) (u : Replies d) (e : ∀ i, i ∉ l → u i = v i) :
    walk B P w g a s t h k l u = k (join B P w g a s t v) := by
  induction l generalizing u with
  | nil =>
    have q : u = v := funext fun i => e i (by simp)
    rw [q]
    rfl
  | cons i l ih =>
    apply (p i (fun x => walk B P w g a s t h k l (put u i x))).trans
    apply ih
    intro j b
    by_cases m : j = i
    · simp [put,m]
    · rw [put,if_neg m]
      exact e j (by simp [m,b])

def engine (B : Board (Fin d)) (P : Palette (Fin d)) : Engine (Fin d) (Box d) where
  token := token
  done := done B
  join := join B P
  action := action B P
  returns := by
    intro w g a s t h k v p
    apply completes a s t h k v p ((g,g) :: P.pairs) (fun _ => id)
    exact fun i b => (b (List.mem_cons_of_mem _ (P.covers i))).elim
  escapes := by
    intro w g a s t h k y p
    exact p _

end Matching.Adversary.Arena.Code
