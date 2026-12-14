import SelectorUseCompose

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

open Saturation (Form)
open Profile (enable left)
open Visibility (heads)

variable {Γ Δ : Ctx} {a : Ty} {A : Sig} {q : Bool} {d n : Nat}
  {t : Tm Γ a} {r : Track Γ a} {v : Family Γ a}

theorem tree (l : Form t q) (g : Uses A t) : Has A q t := by
  induction t generalizing q with
  | var x => exact name x l
  | con j => exact constant rfl l g
  | lam u ih =>
    cases q with
    | false => change Head _ at l; cases l
    | true =>
      change Long _ at l
      cases l with
      | lam h => exact Has.lam (ih (q := true) h g)
  | app f u ih it =>
    exact Has.app l (ih (q := false) (Visit.parts l).1 g.1) (it (q := true) (Visit.parts l).2 g.2)

theorem Plan.simplify (p : Plan A clear d n true r t v) (L : List Nat) :
    ∃ u, Conv (v (enable L)) u ∧ Long u ∧ Uses A u ∧
      size u + n + left L (d+n) ≤ size t + left L d := by
  obtain ⟨k,h,b⟩ := p.save L
  obtain ⟨u,e,l,g,z⟩ := (show Visit.Small A k _ from h)
  exact ⟨u,e,l,g,by omega⟩

theorem Plan.safe (p : Plan A clear d n true r t v) (σ : Sub Γ Δ) :
    Safe 1 a (fun m => sub σ (v m)) := by
  have h : Fits clear v := p.works
  apply h (fun _ => σ)
  constructor
  · intro b i
    have k := term (σ i) (Γ := Δ) (Δ := Δ) (fun _ => vars) (fun x => safe_var x)
    simp only [sub_id] at k
    exact k
  · intro _ x _ u; cases u

theorem Safe.support (h : Safe 1 a v) :
    ∃ L, L.length < heads (nf (v full)) ∧ ∀ m, Keeps m L → Conv (v full) (v m) := by
  obtain ⟨u,L,l,b,w⟩ := h.read
  have g := w _ (all_on L)
  refine ⟨L,?_,fun m e => g.trans (w m e).symm⟩
  rw [g.same_nf,(Tally.long_code _).1 l]
  exact b

end Matching.SelectorUse
