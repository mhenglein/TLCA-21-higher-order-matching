import ScanValues

namespace Matching.Scan

open HOM.Surface (replacement)
open GroundConversion (ev emptyEnv ev_sub)
open TypedSpines (arrows)

variable {a : GT} {ts : List GT}

theorem back (l : GTm [a] .o) (r : GTm [] .o) (v : Tm [] (mono a))
    (h : Conv (sub (push v empty) (put l)) (put r)) :
    ev (GroundConversion.sub l (replacement (recover v))) emptyEnv = ev r emptyEnv := by
  have z := h.semantic constants Empty
  rw [eval_sub] at z
  let p : GroundConversion.Env [a] := fun x => ev (replacement (recover v) x) emptyEnv
  rw [ev_sub _ _ _ p (fun _ => rfl)]
  have s : eval constants (fun x => eval constants Empty (push v empty x)) (put l) =
      ev l p := by
    refine up l (fun x => eval constants Empty (push v empty x)) p ?_
    intro b x
    cases x with
    | z => exact recovery v
    | s i => cases i
  exact s.symm.trans (z.trans (up r Empty emptyEnv (fun x => nomatch x)))

def item (r : HOM.Row ts) : Row (mono (arrows ts)) :=
  ⟨put (HOM.Surface.left r),put (HOM.Surface.right r)⟩

theorem row_back (r : HOM.Row ts) (v : Tm [] (mono (arrows ts)))
    (h : Conv (sub (push v empty) (item r).input) (item r).goal) :
    r.Holds (recover v) := by
  have m := back (HOM.Surface.left r) (HOM.Surface.right r) v h
  rw [HOM.Surface.left,HOM.Surface.feed_sub,HOM.Surface.right,GroundConversion.numeral_val] at m
  exact (HOM.Row.holds_iff _ _).mpr m

theorem row_forward (r : HOM.Row ts) (v : GTm [] (arrows ts)) (h : r.Holds v) :
    Conv (sub (push (put v) empty) (item r).input) (item r).goal := by
  have p : GroundConversion.Eqv (GroundConversion.sub (HOM.Surface.left r) (replacement v))
      (HOM.Surface.right r) := by
    rw [HOM.Surface.left,HOM.Surface.feed_sub]
    exact h
  have q := promote p
  rw [put_sub (HOM.Surface.left r) (replacement v) (push (put v) empty) (by intro _ x; cases x with
    | z => rfl
    | s i => cases i)] at q
  exact q

def compile (m : HOM.Matching) : Problem := join (m.equations.map item)

theorem equivalent (m : HOM.Matching) : Solvable (compile m) ↔ m.Solvable := by
  rw [compile,single]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨recover v,fun r hr => row_back r v (h _ (List.mem_map.mpr ⟨r,hr,rfl⟩))⟩
  · rintro ⟨v,h⟩
    refine ⟨put v,?_⟩
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact row_forward r v (h r hr)

theorem one (m : HOM.Matching) :
    (compile m).result = O ∧ ∃ x, (compile m).unknowns = [x] ∧ x.order = 5 :=
  ⟨rfl,mono (arrows m.parameters),rfl,(degree _).trans m.fifth⟩

end Matching.Scan
