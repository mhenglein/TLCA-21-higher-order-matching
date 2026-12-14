import ScanVisitOne

namespace Matching.Scan.Visit

open TraceCut (Trial params wrap supply trial Fits Sample Ordered Marked visits Tape Word
  quiet mute silent)
open Positive (Args Probe fill)
open TypedSpines (arrows)
open HOM (Inputs Query)
variable {L : Type} {ts : List GT} {Γ Δ : Ctx} {a b : Ty} {n : Nat}
open HOM.PCP (Input reduce alphabet constraints)
open HOM.Computability (Data Eval)
open HOM.Computability.Printing (bitsCode)

def Joint (n : Nat) (ps : List (Trial Γ)) (t : Tm Γ (.atom i)) :=
  ∃ u, Fits n u ∧ ∀ q ∈ ps, Conv (sub q.give u) (sub q.give t)

theorem lift {m : HOM.Matching} {t : Body (kind m.parameters)} (h : SolvesRows m t)
    (g : Joint n (trials m) t) : Live.ExistsWidth (compile m) n := by
  obtain ⟨u,k,v⟩ := g
  apply (same _ _).mp
  refine ⟨u,k,?_⟩
  intro r l
  exact (v _ (List.mem_map.mpr ⟨r,l,rfl⟩)).same_nf.trans (h r l)

def Separate (ps : List (Trial Γ)) (t : Tm Γ (.atom i)) :=
  ∃ r rs, ps = r :: rs ∧ Joint 0 [r] t ∧ Joint 0 rs t

def second (Γ : Ctx) (i : Nat) : Tm Γ (.atom i) := .app (.con 1 : Tm Γ (O ⇒ .atom i)) (.con 0)

theorem zero (Γ : Ctx) (i : Nat) : Fits 0 (second Γ i) := by
  have h : Live.active (second Γ i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j h
    have k := Live.mem.mp h
    cases k
  have y : Live.width (second Γ i) ≤ 0 := by rw [Live.width,h]; exact Nat.le_refl 0
  exact ⟨.base (.app (.con _) (.base (.con _))),
    (Bool.and_eq_true _ _).mpr ⟨decide_eq_true y,rfl⟩⟩

theorem apart {ps : List (Trial Γ)} {t : Tm Γ (.atom i)} (d : Demands ps t) :
    Separate ps t := by
  obtain ⟨r,rs,e,x,y⟩ := d
  refine ⟨r,rs,e,⟨.con 0,⟨.base (.con _),rfl⟩,?_⟩,second Γ i,zero Γ i,?_⟩
  · intro q k
    obtain rfl := List.mem_singleton.mp k
    exact conv_iff.mpr x.symm
  · intro q k
    exact conv_iff.mpr (y q k).symm

/-- A long term satisfies the prescribed observations. The first
trial alone and all remaining trials together fit at width zero. -/
def Hard (m : HOM.Matching) (n : Nat) :=
  let a := kind m.parameters
  let ps := trials m
  Group a.result ps ∧ ∃ t : Body a, Long t ∧ SolvesRows m t ∧
    Sample (frame (compile m).rhs) a t ps ∧ Demands ps t ∧ Separate ps t ∧ ¬Joint n ps t

theorem hard (p : Input) {n : Nat} (s : Solvable (instanceOf p))
    (v : ¬Live.ExistsWidth (instanceOf p) n) : Hard (reduce p) n := by
  obtain ⟨t,l,h⟩ := has_body (reduce p) s
  have d := demands p t h
  exact ⟨one_group _ _,t,l,h,sample _ _ h,d,apart d,fun j => v (lift h j)⟩

end Matching.Scan.Visit
