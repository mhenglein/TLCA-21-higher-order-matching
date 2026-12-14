import CallbackShrink

/-! The temporary parameters are removed here. Only the original
parameter context, one local unary binder and a computable sum of
trial costs contribute to the live-width bound. -/
namespace Matching.Callback

open TraceCut (Trial Fits)
open Ground (higher)

variable {Γ Δ : Ctx} {M i n : Nat} {A : Sig}

theorem expand_sub (σ : Sub Γ Δ) (t : Tm Γ a) (p : Trial Δ) :
    sub (expand σ p).give t = sub p.give (sub σ t) :=
  (sub_sub _ _ _).symm

theorem bill_map (ps : List (Trial Δ)) (σ : Sub Γ Δ) (t : Tm Γ (O i)) :
    bill (ps.map (expand σ)) t = bill ps (sub σ t) := by
  unfold bill
  simp only [List.map_map,Function.comp_def,expand_sub]
  rfl

def need (ps : List (Trial Γ)) (t : Tm Γ (O i)) (M : Nat) :=
  (higher Γ).length + 1 + bill ps t * M

theorem compress (s : Symbols M A) (r : InRange M Δ) (k : ∀ a ∈ Δ, Kind a)
    (t : Tm Δ (O i)) (l : Long t) (v : Uses A t) (ps : List (Trial Δ)) (b : need ps t M ≤ n) :
    ∃ w, Fits n w ∧ Matches ps t w := by
  obtain ⟨Γ,σ,⟨g,c,B,rate,f,z⟩,p⟩ := available r k
  obtain ⟨ρ,e⟩ := p.sectionOf
  have q : ∀ x ∈ ps.map (expand σ), Input B 0 (onTrial x) := by
    intro x u
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp u
    exact z _
  obtain ⟨u,h,_,d,cost⟩ := minimum f s c q (Ground.ren_shape t ρ v).1 ((Cellular.keeps t ρ).1 l)
  rw [bill_map,e] at cost
  unfold need at b
  obtain ⟨w,a,y⟩ := (insert_width u σ g (n := n) (by omega)).1 h
  refine ⟨w,y,?_⟩
  intro j u'
  have eq := d _ (List.mem_map_of_mem u')
  rw [expand_sub,expand_sub,e] at eq
  exact eq.trans (a.subst _)

end Matching.Callback
