import StretchAvailable

namespace Matching.StretchOps

open Callback
open TraceCut (Trial Fits)

def need (F : Frame) (M N : Nat) (Δ : Ctx) :=
  count Δ + 1 + limit F M N (room Δ)

variable {Γ Δ : Ctx} {F : Frame} {A : Sig} {M N i n : Nat}

theorem compress (s : Alphabet F M A) (a : Scale F M (O i)) (l : ∀ a ∈ Δ, Extras F M a)
    (h : ∀ a ∈ Δ, Kind a) (t : Tm Δ (O i)) (o : Long t) (v : Uses A t)
    (ps : List (Trial Δ)) (z : ∀ p ∈ ps, Succeeds F t p) (q : ps.length ≤ N)
    (k : need F M N Δ ≤ n) :
    ∃ w, Fits n w ∧ Matches ps t w := by
  obtain ⟨Γ,σ,⟨g,p,y⟩,c,b⟩ := available F A l h
  obtain ⟨ρ,e⟩ := c.sectionOf
  have r : Valid F p.labels p.plan (ps.map (expand σ)) (ren ρ t) := by
    intro j m
    obtain ⟨u,d,rfl⟩ := List.mem_map.mp m
    refine ⟨(y u).1,(y u).2,?_⟩
    have eq : sub (expand σ u).give (ren ρ t) = sub u.give t :=
      (expand_sub _ _ _).trans (congrArg (sub u.give) (e t))
    unfold Succeeds
    rw [eq]
    exact z u d
  have q' : (ps.map (expand σ)).length ≤ N := by rwa [List.length_map]
  obtain ⟨u,lu,_,m,d⟩ := shorten s a (Ground.ren_shape t ρ v).1 ((Cellular.keeps _ _).1 o)
    p r q' (Nat.le_trans (count_le _) b)
  have le := Nat.le_trans (Nat.le_add_left _ _) d
  have space : count Δ + 1 + Ground.expense u ≤ n :=
    Nat.le_trans (Nat.add_le_add_left le _) k
  obtain ⟨w,x,j⟩ := (inline_width u σ g space).1 lu
  refine ⟨w,j,?_⟩
  intro p z
  have e' := m _ (List.mem_map_of_mem z)
  rw [expand_sub,expand_sub,e] at e'
  exact e'.trans (x.subst _)

end Matching.StretchOps
