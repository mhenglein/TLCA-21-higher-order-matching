import VisitPacket

namespace Matching.Visit

open Profile
open Saturation (Form)

open TraceCut (Trial)
open Visibility (heads)
open Matching.Callback (Matches)

def cost (ps : List (Trial Γ)) (t : Tm Γ (.atom i)) :=
  (ps.map fun r => heads (nf (sub r.give t))).sum

def Minimum (A : Sig) (ps : List (Trial Γ)) (t : Tm Γ (.atom i)) :=
  ∀ v, Long v → Uses A v → Matches ps t v → size t ≤ size v

variable {Γ Ω : Ctx} {i n r : Nat} {A : Sig} {u : Tm Ω (.atom i)} {t : Tm Γ (.atom i)}
  {ps : List (Trial Γ)} {p : Labels Ω} {σ : Sub Ω Γ}

theorem Plan.pay (h : Plan A p σ n 0 r true t u) (r : Trial Γ) :
    ∃ L, L.length < 2 * heads (nf (sub r.give t)) ∧
      ∀ m, Keeps m L → Conv (sub r.give t) (sub r.give (sub σ (change m p 0 u))) := by
  obtain ⟨L,w,z⟩ := Matching.Relay.ground p (fun j => sub r.give (σ j)) u
  have e := h.original.subst r.give
  rw [sub_sub] at e
  rw [conv_iff.mp e] at w
  refine ⟨L,w,?_⟩
  intro m v
  rw [sub_sub]
  exact e.symm.trans (z m v)

theorem Plan.all (h : Plan A p σ n 0 r true t u) (ps : List (Trial Γ)) :
    ∃ L : List Nat, L.length + ps.length ≤ 2 * cost ps t ∧
      ∀ m, Keeps m L → Matches ps t (sub σ (change m p 0 u)) := by
  induction ps with
  | nil => exact ⟨[],Nat.zero_le _,by intro _ _ _ a; cases a⟩
  | cons r ps ih =>
    obtain ⟨M,j,v⟩ := ih
    obtain ⟨N,g,y⟩ := h.pay r
    refine ⟨N ++ M,?_,?_⟩
    · rw [List.length_append,List.length_cons]
      simp only [cost,List.map_cons,List.sum_cons] at j ⊢
      omega
    · intro m w b p
      rcases List.mem_cons.mp p with rfl | e
      · exact y _ (fun _ l => w _ (List.mem_append_left _ l))
      · exact v m (fun _ l => w _ (List.mem_append_right _ l)) _ e

end Matching.Visit
