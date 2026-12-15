import SideRoot

namespace Matching.Side

open Ground (expense)
open Visit (size positive both_sizes Valid Route Reserve)
open Matching.Callback (Batch blockFee)
open Positive (Args fill)
open Visit (move run)
open Profile (Callback)

inductive Marked (ρ : Ren Δ Γ) : {a b : Ty} → Tm Γ a → Tm Γ b → Prop
  | atArg {b : Ty} {k : Nat} (g : Tm Δ (Callback b.result k ⇒ b))
       (s : Args Δ b) (x : Tm Γ (Callback b.result k)) : Marked ρ x (run ρ g s x)

variable {Γ Δ : Ctx} {ρ : Ren Δ Γ} {a b : Ty} {x : Tm Γ a} {t : Tm Γ b}

theorem Select.principal (p : Select x t) (w : patch t = t) (v : x ≠ spare Γ a) :
    number b < number (initial t) := by
  induction p with
  | @right b f _ =>
    have d : a.result = b.result := Classical.byContradiction (fun k => v ((unchanged w).2 k))
    have m := (remaining f).2.1
    rw [number,ite_eq_left d] at m
    exact m
  | left _ _ ih =>
    have m := ih (unchanged w).1
    rw [number] at m
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) m

theorem Select.before (p : Select x t) (h : Old ρ)
    (l : Head t) (m : 3 < (initial t).order) (shape : Shape (initial t))
    (w : patch t = t) (v : x ≠ spare Γ a) (s : Args Δ b) :
    Marked ρ x (fill (move ρ s) t) := by
  induction p with
  | @right b f _ =>
    have d : a.result = b.result := Classical.byContradiction (fun k => v ((unchanged w).2 k))
    have r : ∃ k, a = Callback b.result k :=
      ⟨_,(unary_arr ((remaining f).2.2 shape.2)).1 d⟩
    obtain ⟨g,e⟩ := lifted h (Visit.parts (q := false) l).1 m (unchanged w).1 (by
      rw [number,ite_eq_left d]
      exact Nat.le_trans shape.1 (Nat.le_add_left _ _))
    obtain ⟨k,rfl⟩ := r
    rw [← e]
    exact Marked.atArg (k := k) g s _
  | @left b c f u p _ ih =>
    obtain ⟨y,g⟩ := unchanged w
    have q := p.principal y v
    have z : number (initial f) ≤ 1 := shape.1
    rw [number] at q
    have d : b.result ≠ c.result := by
      intro e
      rw [ite_eq_left e] at q
      omega
    have k := ih (Visit.parts (q := false) l).1 m shape y (.more (spare _ _) s)
    rw [move,ren_spare,fill,← g d] at k
    exact k

end Matching.Side
