import LoftBoard

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

open Visibility (heads)
open Profile (change keep_all)
open Visit (sameΓ exists_board)

variable {v : Family Γ (.atom i)}

/-- One mask per trial. Fewer than three entries per output
head suffice even if a marked call is visited repeatedly. -/
theorem Chain.support (s : @Chain Γ Γ (@sameΓ Γ) 0 (.atom i) v) :
    ∃ L, L.length < 3 * heads (nf (v full)) ∧ ∀ m, Keeps m L → Conv (v full) (v m) := by
  obtain ⟨d,e⟩ := no_marker (v full)
  obtain ⟨L,k,c⟩ := s.intermediate d e
  obtain ⟨Ω,r,σ,η,h⟩ := exists_board sameΓ (s.list d)
  obtain ⟨t,w⟩ := s.board d (enable L) h
  have z := w full
  rw [keep_all] at z
  have q := c.trans z.symm
  obtain ⟨U,b,y⟩ := Matching.Relay.ground r σ t
  rw [← q.same_nf] at b
  refine ⟨L ++ U,by rw [List.length_append]; omega,?_⟩
  intro m g
  have p := y m (fun x f => g x (List.mem_append_right _ f))
  have u := q.trans (p.trans (w m))
  have a : ∀ n, enable L n = true → m n = true :=
    fun n l => g n (List.mem_append_left _ (of_decide_eq_true l))
  exact u.trans (Covered.out (ρ := sameΓ) (s.finish d _ m a) (e.conv u))

theorem Chain.trial (s : @Chain Γ Γ (@sameΓ Γ) 0 (.atom i) v) (σ : Sub Γ Δ) :
    ∃ L, L.length < 3 * heads (nf (sub σ (v full))) ∧
      ∀ m, Keeps m L → Conv (sub σ (v full)) (sub σ (v m)) := by
  have q : Extends sameΓ σ sameΓ σ := fun x => (ren_id _).symm
  obtain ⟨w⟩ := s.specialize q
  exact w.support

theorem Chain.group (s : @Chain Γ Γ (@sameΓ Γ) 0 (.atom i) v)
    (ps : List (TraceCut.Trial Γ)) :
    ∃ L, L.length + ps.length ≤ 3 * Visit.cost ps (v full) ∧
      ∀ m, Keeps m L → Matching.Callback.Matches ps (v full) (v m) := by
  induction ps with
  | nil => exact ⟨[],Nat.le_refl _,by intro _ _ _ h; cases h⟩
  | cons p ps ih =>
    obtain ⟨L,k,w⟩ := ih
    obtain ⟨U,b,h⟩ := s.trial p.give
    refine ⟨U ++ L,?_,?_⟩
    · simp only [Visit.cost,List.map_cons,List.sum_cons,List.length_cons,List.length_append] at k ⊢
      omega
    · intro m g x r
      rcases List.mem_cons.mp r with rfl|y
      · exact h m (fun j e => g j (List.mem_append_left _ e))
      · exact w m (fun j e => g j (List.mem_append_right _ e)) x y

end Matching.Loft
