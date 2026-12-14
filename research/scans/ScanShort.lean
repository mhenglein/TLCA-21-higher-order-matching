import ScanChargeRead
import ScanBounded

namespace Matching.Scan.Track

open HOM.Extraction (Sem SEnv Body stateS allocS readerS fieldS pinS slotIndices outerSummary evalS)
open Live (width refs narrow)
variable {L : Type} {Γ : Ctx} {a : Ty} {b : GT} {k n i : Nat} {T : List (Option Nat)}

open HOM.PCP (Input reduce extract extract_correct)
open TypedSpines (arrows)

/-- Keep the original candidate. All row successes transfer to the
same recovered term, including when other constants occurred in it. -/
theorem held (m : HOM.Matching) (s : Candidate (compile m)) (e : Solves (compile m) s) :
    ∀ r ∈ m.equations,
      r.Holds (recover (s (.vz : Var [mono (arrows m.parameters)] _))) := by
  intro r h
  have t := (rows (m.equations.map item) s).mp e (item r) (List.mem_map.mpr ⟨r,h,rfl⟩)
  have v : @push [] [] (mono (arrows m.parameters)) (s .vz) empty = @s := by
    funext _ i
    cases i with
    | vz => rfl
    | vs j => cases j
  apply row_back
  rw [v]
  exact t

theorem short (p : Input) {n : Nat} (h : Live.ExistsWidth (instanceOf p) n) : Short p n := by
  obtain ⟨s,e,w⟩ := h
  let x : Var [mono (HOM.unknown (HOM.PCP.alphabet p))]
      (mono (HOM.unknown (HOM.PCP.alphabet p))) := .vz
  have z := extract_correct p (recover (s x)) (held (reduce p) s e)
  refine ⟨extract p (recover (s x)),?_,z⟩
  unfold extract
  apply Nat.le_trans (List.length_filterMap_le _ _)
  exact cost _ (reified _ (s x) (w x).1 (w x).2)

end Matching.Scan.Track
