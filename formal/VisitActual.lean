import VisitSlots

namespace Matching.Visit

open Profile
open Saturation (Form)

open Positive (Args)

def attach (g : Tm Γ (Callback b.result k ⇒ b)) (s : Args Γ b) : Host Γ :=
  ⟨b.result,k,fixed g s⟩

variable {Γ Δ : Ctx} {b : Ty} {k : Nat} {A : Sig} {ρ : Ren Γ Δ}
  {g : Tm Γ (Callback b.result k ⇒ b)} {s : Args Γ b} {x : Tm Δ (Callback b.result k)}

/-- The selected argument may be in any position. The head
with its earlier arguments, and the later arguments, all
come from Γ. The child itself is unrestricted. -/
theorem actual (l : Long (run ρ g s x)) (v : Uses A (run ρ g s x)) :
    Site A ρ (attach g s) (run ρ g s x) x := by
  have h := head_fill _ _ l v
  obtain ⟨f,p⟩ := parts (q := false) h.1
  refine ⟨p,h.2.2,job _ _ _ _,?_,?_⟩
  · obtain ⟨_,_,c,_⟩ := expand l v h.1 h.2
    rw [both_sizes] at c
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (positive _)) c
  · intro y r a
    change Tm Δ (Callback b.result k) at y
    obtain ⟨b,j,_,d⟩ := expand l v (Head.app f r) ⟨h.2.1,a⟩
    rw [both_sizes,both_sizes] at d
    have m : size (run ρ g s y) + size x ≤ size (run ρ g s x) + size y := by
      unfold run
      omega
    exact ⟨_,job _ _ _ _,b,j,m⟩

theorem step {ss : List (Host Γ)} (l : Long (run ρ g s x)) (v : Uses A (run ρ g s x))
    (h : Along A Γ ρ x ss) : Along A Γ ρ (run ρ g s x) (attach g s :: ss) :=
  .mark (actual l v) h

end Matching.Visit
