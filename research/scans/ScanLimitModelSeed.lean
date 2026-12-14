import ScanLimitSeed
import ScanSignature

namespace Matching.Scan.Limit

open HOM.Computability (Data)
open OneWorld (Point)
variable {F : Frame} {k : Nat} {s : OneWorld.Seed F k} {q : Problem}

/-- Enumeration indices encode the finite ground values. The enumeration
may have duplicates, because the first matching index determines the value. -/
theorem model_tab (F : Frame) : Nonempty (Tab (F.Base 0)) := by
  let t : Table (F.Base 0) := F.table O
  letI : DecidableEq (F.Base 0) := fun x y =>
    if h : t.eq x y = true then isTrue ((t.correct x y).mp h)
    else isFalse (fun e => h ((t.correct x y).mpr e))
  refine ⟨⟨fun x => Data.nat (t.rows.idxOf x),?_,t.rows,t.covers,F.interp O 0⟩⟩
  intro x y h
  have e : t.rows.idxOf x = t.rows.idxOf y := Data.nat_injective h
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (t.covers x)),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem (t.covers y))]
  simp only [e]

def model_seed (s : OneWorld.Seed F k) (q : Problem) : Seed (F.Base 0) k :=
  ⟨s.act,OneWorld.accepts s q 0⟩

theorem model_ok (u : OneWorld.valid s q = true) : OK (model_seed s q) :=
  ⟨(OneWorld.rules u).1, fun r v h m => (OneWorld.rules u).2 r h v m,
    (OneWorld.base u 0).2⟩

theorem model_holds (s : OneWorld.Seed F k) (q : Problem)
    (a : Ty) (o : One a) (v : Point k → F.Value a) :
    OneWorld.holds s q a v = true ↔ Holds (model_seed s q) a v := by
  induction a with
  | atom i =>
    change i = 0 at o
    subst i
    rfl
  | arr b c l r =>
    simp only [OneWorld.holds,OneWorld.all,OneWorld.imp,Holds,l o.1,r o.2]
    rfl

end Matching.Scan.Limit
