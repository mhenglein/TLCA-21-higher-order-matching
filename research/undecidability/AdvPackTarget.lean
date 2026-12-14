import AdvPackSyntax

/-! The right side is always λf x g. g (f (f x)). It has order
    three, the type of g changing the data atom to the answer atom. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

abbrev Result := U ⇒ o ⇒ (o ⇒ Ans) ⇒ Ans

def readout : Tm Γ (Target ⇒ Result) :=
  .lam (.lam (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.lam
    (.app (.var (.vs .vz))
      (.app (.app (.var .vz) (.var (.vs (.vs (.vs .vz))))) (.var (.vs (.vs .vz))))))))))

def answer2 : Tm [] Result :=
  .lam (.lam (.lam (.app (.var .vz)
    (.app (.var (.vs (.vs .vz))) (.app (.var (.vs (.vs .vz))) (.var (.vs .vz)))))))

theorem test (t : Tm [] Target) :
    Conv (.app readout t) answer2 ↔ eval dark nil t observeEnd = some 2 := by
  constructor
  · intro h
    exact congrArg (fun w : Model Result => w Powers.up (some 0) id) (h.semantic dark nil)
  · intro h
    exact (Conv.app (Conv.refl readout) ((recognizeEnd t 2).mp h)).trans (conv_iff.mpr rfl)

def packed (B : Board (Fin d)) (P : Palette (Fin d)) : Problem :=
  ⟨[Unknown d],Result,.app readout (collect B P (script B P)),answer2⟩

def fixed (M : Queue.Machine m) := packed (board M) (canonical (m+6))

theorem packed_test (B : Board (Fin d)) (P : Palette (Fin d)) (σ : Sub [Unknown d] []) :
    Solves (packed B P) σ ↔
      eval dark (fun i => eval dark nil (σ i)) (collect B P (script B P)) observeEnd = some 2 := by
  change Conv (.app readout (sub σ (collect B P (script B P)))) answer2 ↔ _
  rw [test,eval_sub]

theorem packed_iff (B : Board (Fin d)) (P : Palette (Fin d)) (σ : Sub [Unknown d] []) :
    Solves (packed B P) σ ↔ Solves (equation B P) σ := by
  rw [packed_test,solve_iff]
  let e : Assignment Counts [Unknown d] := fun i => eval dark nil (σ i)
  rcases extract_control (valid B P) (σ .vz) with bad|⟨u,p,h⟩
  · constructor
    · intro a
      unfold script collect at a
      rw [List.foldr_cons,eval_add] at a
      exact nomatch (bad _ _).symm.trans a
    · intro a
      exact nomatch (bad _ _).symm.trans (a ⟨kill B,two,one⟩ List.mem_cons_self)
  · rw [eval_collect (B := B) (P := P) (v := u) e h,total_iff p]
    exact forall_congr' fun j => forall_congr' fun _ => by rw [h]

theorem fixed_equiv (M : Queue.Machine m) :
    Solvable (instanceOf M) ↔ Solvable (fixed M) :=
  exists_congr fun _ => (packed_iff _ _ _).symm

theorem fixed_reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ Solvable (fixed M) :=
  (reduction M).trans (fixed_equiv M)

theorem pure_fixed (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ PureSolvable (fixed M) := by
  constructor
  · intro h
    obtain ⟨σ,q,s⟩ := (pure_reduction M).mp h
    exact ⟨σ,(packed_iff _ _ _).mpr q,s⟩
  · exact fun h => (fixed_reduction M).mpr (pure_implies h)

end Matching.Adversary.Arena.Code.Pack
