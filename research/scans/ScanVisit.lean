import ScanTape
import TraceCutGroup
import TraceCutSuite

namespace Matching.Scan.Visit

open TraceCut (Trial params wrap supply trial Fits Sample Ordered Marked visits Tape Word
  quiet mute silent)
open Positive (Args Probe fill)
open TypedSpines (arrows)
open HOM (Inputs Query)
variable {L : Type} {ts : List GT} {Γ Δ : Ctx} {a b : Ty} {n : Nat}

/-- The relation on ground values compares entire visit words,
including later visits to the same mark. -/
def Before : (b : Ty) → Tape b → Tape b → Prop
  | .atom _, x, y => x <+: y
  | .arr s t, f, g => ∀ x y, Before s x y → Before t (f x) (g y)

theorem least (a : Ty) (v : Tape a) : Before a (quiet a) v := by
  induction a with
  | atom => exact ⟨_,rfl⟩
  | arr _ _ _ ih => exact fun _ y _ => ih (v y)

def Earlier (e f : Assignment Word Γ) := ∀ {b} (j : Var Γ b), Before b (e j) (f j)

theorem follows (t : Tm Γ a) (e f : Assignment Word Γ) (h : Earlier e f) :
    Before a (eval mute e t) (eval mute f t) := by
  induction t with
  | var j => exact h j
  | con => exact least _ _
  | app g x l r => exact l e f h _ _ (r e f h)
  | lam t ih =>
    intro x y v
    apply ih (extend x e) (extend y f)
    intro b j
    cases j with
    | vz => exact v
    | vs j => exact h j

def Common (p q : Trial Γ) := Earlier (p.use mute silent) (q.use mute silent)

theorem before_word {p q : Trial Γ} (h : Common p q) (t : Marked Γ n) :
    visits p t <+: visits q t := by
  apply follows t.body (fun j => TraceCut.read p (t.key j)) (fun j => TraceCut.read q (t.key j))
  intro b i
  change Before b (TraceCut.read p (t.key i)) (TraceCut.read q (t.key i))
  cases t.key i with
  | ordinary j => exact h j
  | tag j =>
    intro x y s
    obtain ⟨z,rfl⟩ := s
    exact ⟨z,rfl⟩

theorem ordered (ps : List (Trial Γ)) (p : Trial Γ) (m : p ∈ ps)
    (h : ∀ q ∈ ps, Common p q) (i : Nat) : Ordered i ps := by
  intro _ t
  refine ⟨p,m,?_⟩
  intro q r
  apply TraceCut.initial
  obtain ⟨z,k⟩ := before_word (h q r) t
  intro S j y
  rw [← k,List.find?_append,y]
  rfl

end Matching.Scan.Visit
