import ScanChargeHeads

namespace Matching.Scan.Track

open HOM.Extraction (Sem SEnv Body stateS allocS readerS fieldS pinS slotIndices outerSummary evalS)
open Live (width refs narrow)
variable {L : Type} {Γ : Ctx} {a : Ty} {b : GT} {k n i : Nat} {T : List (Option Nat)}

abbrev Tag := Nat → Option Nat

def Tracks (p : SEnv L (Γ.map forget)) (tag : Tag) :=
  ∀ {a} (x : Var Γ a), Role L (forget a) (p (index x)) (tag x.level)

def Named (t : Tm Γ a) (tag : Tag) (T : List (Option Nat)) :=
  ∀ j ∈ refs t, tag j ∈ T

def next (tag : Tag) (n : Nat) (v : Option Nat) : Tag :=
  fun i => if i = n then v else tag i

theorem under {tag : Tag} {p : SEnv L (Γ.map forget)} (h : Tracks (Γ := Γ) p tag)
    {x : Sem L (forget a)} {j : Option Nat} (s : Role L (forget a) x j) :
    Tracks (Γ := a :: Γ) (HOM.Extraction.extend x p) (next tag Γ.length j) := by
  intro b i
  cases i with
  | vz =>
    rw [Var.level,next,ite_eq_left rfl]
    exact s
  | vs i =>
    rw [Var.level,next,ite_eq_right (Nat.ne_of_lt i.lt)]
    exact h i

theorem bind {b' : Ty} {t : Tm (a :: Γ) b'} {tag : Tag} (p : Named (.lam t) tag T) (j : Option Nat) :
    Named t (next tag Γ.length j) (j :: T) := by
  intro i k
  rw [next]
  split
  · exact List.mem_cons_self
  · next h =>
    have l := Live.in_scope k
    rw [List.length_cons] at l
    exact List.mem_cons_of_mem _ (p i (List.mem_filter.mpr ⟨k,decide_eq_true (by omega)⟩))

theorem blank_head {g : List GT} (p : SEnv L g) (a : GT) :
    HeadOK k L T a (evalS (blank g a) p) := by
  induction a generalizing g with
  | o => exact quiet (fun _ => rfl) (fun _ => rfl)
  | arr a b _ ih => exact fun x _ => ih _

theorem constant_head {g : List GT} (p : SEnv L g) (a : Ty) (i : Nat) :
    HeadOK k L T (forget a) (evalS (atom g a i) p) := by
  by_cases h : a = D
  · subst a
    by_cases e : i = 1
    · subst i
      exact fun _ _ => quiet (fun _ => rfl) (fun _ => rfl)
    · simp only [atom,dite_true,e,↓reduceIte]
      exact blank_head _ _
  · simp only [atom,h]
    exact blank_head _ _

end Matching.Scan.Track
