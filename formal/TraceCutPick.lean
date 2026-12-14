import TraceCutGate

/-! A gate can be chosen with bounded live width independent of
the trials and of the number of marks. -/
namespace Matching.TraceCut

open Cellular (cap Room run off raw ready realize)
open Live (narrow)
open Ground (higher)

variable {Γ : Ctx} {i : Nat}

def allowance (Γ : Ctx) := (higher Γ).length + peak (Γ.map cap)

theorem room (Γ : Ctx) : Room Γ (allowance Γ) :=
  fun x => Nat.add_le_add_left (le_peak (List.mem_map.mpr ⟨_,x.mem,rfl⟩)) _

theorem small (g : Gate Γ i) :
    ∃ h : Gate Γ i, Long h ∧ narrow (allowance (Pair Γ i)) h = true ∧
      ∀ p b, Takes h p b ↔ Takes g p b := by
  let v := Exposure.normal g
  have r := (ready (i := i) v).1 (Exposure.correct g).2
  obtain ⟨h,l,w,e⟩ := realize (r rfl) (room _)
  refine ⟨h,l,w,?_⟩
  intro p b
  unfold Takes
  rw [e]
  exact iff_of_eq (congrArg (· = true)
    ((Exposure.correct g).1.semantic off (raw (lamp p i b))).symm)

def Tested (ps : List (Trial Γ)) (g : Gate Γ i) (m : Trial Γ → Bool) :=
  ∀ p ∈ ps, Takes g p (m p)

def Divides (ps : List (Trial Γ)) (m : Trial Γ → Bool) :=
  (∃ p ∈ ps, m p = true) ∧ (∃ q ∈ ps, m q = false)

def United (i : Nat) (ps : List (Trial Γ)) :=
  ∀ (g : Gate Γ i) (m : Trial Γ → Bool), Tested ps g m → ¬Divides ps m

theorem bounded (ps : List (Trial Γ)) (h : ¬United i ps) :
    ∃ (g : Gate Γ i) (m : Trial Γ → Bool), Long g ∧
      narrow (allowance (Pair Γ i)) g = true ∧ Tested ps g m ∧ Divides ps m := by
  unfold United at h
  obtain ⟨g,h⟩ := Classical.not_forall.mp h
  obtain ⟨m,h⟩ := Classical.not_forall.mp h
  have y : Tested ps g m := Classical.byContradiction fun u => h (fun r => False.elim (u r))
  obtain ⟨u,l,w,z⟩ := small g
  exact ⟨u,m,l,w,fun p q => (z p _).mpr (y p q),Classical.byContradiction fun k => h (fun _ => k)⟩

end Matching.TraceCut
