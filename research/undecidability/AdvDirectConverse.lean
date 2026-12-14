import AdvDirectOps
import AdvPackTarget

/-! # A solution to the direct equation supplies a winning plan

The fixed right side is Church two. In the other direction the first
test forces a positive numeral at one point. The fresh-variable argument
then gives one circuit across all rows. A total score of two transfers
from the actual fold to that circuit and forces a win. -/

namespace Matching.Adversary.Direct

open Probe Arena Arena.Paths Arena.Code
open Probe.Level (one two big)
open Powers (Model count offset Tape Counts dark black)
open Trim (o U C A)
open Trace (Base)
variable {I J K : Type} {d n m l : Nat} {a b : Ty} {Γ : Ctx}
variable {B : Board (Fin d)}

open Powers (nil numeral)
open Arena.Code.Pack (Item Kind score script total)

/-- One occurrence of the operation term per row. -/
def shareStep (k : Kind) : Tm Γ (A ⇒ C ⇒ C) :=
  .lam (.lam (Pack.stepTm k (.var (.vs .vz)) (.var .vz)))

theorem eval_share (k : Kind) (e : Assignment Counts Γ) (v : Tm Γ A) (x : Tm Γ C) :
    eval dark e (.app (.app (shareStep k) v) x) =
      Pack.applyStep k (eval dark e v) (eval dark e x) :=
  Pack.eval_step k (extend (a := C) (eval dark e x) (extend (a := A) (eval dark e v) e))
    (.var (.vs .vz)) (.var .vz)

def checkList (B : Board (Fin d)) (P : Palette (Fin d)) (v : Tm Γ (Goal d))
    (l : List (Item (Fin d))) : Tm Γ C :=
  l.foldr (fun i x => Tm.app (.app (shareStep i.1) (runTm B P v i.2)) x) (numeral 2)

def equation (B : Board (Fin d)) (P : Palette (Fin d)) : Problem :=
  ⟨[Goal d],C,checkList B P (.var .vz) (script B P),numeral 2⟩

def fixed (M : Queue.Machine m) := equation (board M) (canonical (m+6))

theorem eval_list (B : Board (Fin d)) (P : Palette (Fin d)) (v : Tm Γ (Goal d))
    (e : Assignment Counts Γ) (l : List (Item (Fin d))) :
    eval dark e (checkList B P v l) = total (run B P (eval dark e v)) l := by
  induction l with
  | nil => exact eval_n _ _
  | cons i l ih =>
    change eval dark e (.app (.app (shareStep _) (runTm B P v _)) (checkList B P v l)) = _
    rw [eval_share,eval_run,ih]
    rfl

theorem solve_iff (B : Board (Fin d)) (P : Palette (Fin d)) (σ : Sub [Goal d] []) :
    Solves (equation B P) σ ↔
      observeEnd (total (run B P (eval dark nil (σ .vz))) (script B P)) = some 2 := by
  change Conv (sub σ (checkList B P (.var .vz) (script B P))) (numeral 2) ↔ _
  rw [← Powers.recognize,Powers.observe,eval_sub,eval_list]
  rfl

variable {u v : Wires (Fin d) 1}

theorem predict_score (h : ∀ r x, Agrees (u r x) (v r x))
    (p : ∀ r, Poly (I := Unit) (fun x => v r (x ()))) (l : List (Item (Fin d))) :
    Agrees (score u l) (score v l) := by
  induction l with
  | nil => exact .refl two
  | cons i l ih =>
    change Agrees (Pack.step i.1 (u i.2) (score u l)) (Pack.step i.1 (v i.2) (score v l))
    have q : Agrees (Pack.probe i.1 (u i.2)) (Pack.probe i.1 (v i.2)) := by
      cases i.1 <;> exact h _ _
    apply (q.mul q).mul
    cases i.1 with
    | close | guard => exact ih
    | hit => exact (h i.2 _).trans ((p i.2).map (x := fun _ => score u l)
        (y := fun _ => score v l) (fun _ => ih))

theorem positive_start {v : Results d 1} {B : Board (Fin d)} {P : Palette (Fin d)}
    (c : closed A (v (kill B)))
    (h : observeEnd (total v (script B P)) = some 2) :
    ∃ i : Pos, v (kill B) (count 2) = count i.val := by
  rcases closed_shape (realizes.app c (count_closed 2)) with bad|⟨i,e⟩
  · change v (kill B) (count 2) id _ = some 2 at h
    exact nomatch (bad _).symm.trans h
  cases i with
  | zero =>
    change v (kill B) (count 2) id (v (kill B) (count 2) _ (some 0)) = some 2 at h
    rw [e] at h
    cases h
  | succ i => exact ⟨⟨_,Nat.succ_pos i⟩,e⟩

theorem forcing (B : Board (Fin d)) (P : Palette (Fin d)) (y : Tm [] (Goal d))
    (success : observeEnd (total (run B P (eval dark nil y)) (script B P)) = some 2) :
    Winning B (request B) := by
  obtain ⟨i,p⟩ := positive_start ⟨_,eval_run nil B P y (kill B)⟩ success
  let z : Place d 1 Empty := (kill B,Empty.elim)
  obtain ⟨f,⟨g,k,q⟩,j⟩ := output (run_safe (I := Empty) B P y)
    (z := z) (t := fun _ => none) (i := number two) (j := i) p
  have acts (r) : Acts (wires f r) (run B P (eval dark nil y) r) := by
    have e : grades (Empty.elim : Empty → Pos) = fun _ => one :=
      funext fun i => nomatch i
    have a := j (r,Empty.elim) (fun _ => none)
    change Acts (unroll (f r) (grades Empty.elim)) _ at a
    rw [e] at a
    exact a
  have actual := (Pack.reads_two (Pack.exact_total acts _)).mp success
  have pred := predict_score (u := wires f) (v := wires g) (fun r x => q _ _)
    (fun r => ((k.specialize).poly r).plug (v := fun _ x => x ()) (fun _ => .input ()))
    (script B P)
  rw [actual] at pred
  have gate : Gate B (wires g) := diag_gate k.specialize.circuit
  exact gate.force _ ((Pack.passes (P := P) gate.shape).mp (pred.resolve_left (by decide)).symm)

theorem converse (B : Board (Fin d)) (P : Palette (Fin d)) :
    Solvable (equation B P) → common B := by
  rintro ⟨σ,h⟩
  exact (winning_iff B).mp (forcing B P (σ .vz) ((solve_iff B P σ).mp h))

end Matching.Adversary.Direct
