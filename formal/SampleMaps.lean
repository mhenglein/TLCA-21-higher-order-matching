import Samples

/-!
A change of variables certifies that a set of assignments can be
tested together. Its composite only has to preserve those assignments.
-/
namespace Matching.Samples

open Rows

variable {b d : Nat} {a c : Ty} {F : Frame} {K : Sig} {h : 2 ≤ d}

namespace Chart

variable (G : Chart F b)

structure Full (K : Sig) (h : 2 ≤ d) : Prop where
  inside : ∀ t i, ∀ {a}, ∀ x : Var (G.ctx t) a, Inside F K h a (G.row t i x)
  cover : ∀ t (e : Assignment F.Base (G.ctx t)),
    (∀ {a}, ∀ x : Var (G.ctx t) a, Inside F K h a (e x)) →
    ∃ i, ∀ {a}, ∀ x : Var (G.ctx t) a, G.row t i x = e x
  unique : ∀ t i j, (∀ {a}, ∀ x : Var (G.ctx t) a, G.row t i x = G.row t j x) → i = j

def RetractsOn (t : G.State) (a c : Ty) (R : Fin (G.n t) → F.Value a → Prop) :=
  ∃ u, G.need u c ∧ ∃ (ρ : Ren (a :: G.ctx t) (G.ctx u))
    (τ : Ren (G.ctx u) (a :: G.ctx t)), ∀ i y, R i y →
      ∀ {z}, ∀ w : Var (a :: G.ctx t) z,
        extend y (G.row t i) (τ (ρ w)) = extend y (G.row t i) w

variable {G} {t u : G.State}

theorem map_exists (full : G.Full K h) (ρ : Ren (G.ctx t) (G.ctx u)) :
    ∃ s, G.Transfer t u s ρ := by
  have q (j : Fin (G.n u)) := full.cover t (fun x => G.row u j (ρ x))
    (fun x => full.inside u j (ρ x))
  exact ⟨fun j => Classical.choose (q j),fun j => Classical.choose_spec (q j)⟩

theorem fits_of_retract (full : G.Full K h)
    {R : Fin (G.n t) → F.Value a → Prop}
    (small : ∀ i y, R i y → Inside F K h a y) (p : G.RetractsOn t a c R) :
    G.Fits t a c R := by
  obtain ⟨v,hv,ρ,τ,q⟩ := p
  let r : Ren (G.ctx t) (G.ctx v) := fun w => ρ (.vs w)
  obtain ⟨s,g⟩ := map_exists full r
  refine ⟨v,hv,s,r,ρ .vz,τ,g,?_⟩
  intro i y hy
  have good : ∀ {z}, ∀ w : Var (a :: G.ctx t) z, Inside F K h z (extend y (G.row t i) w) := by
    intro z w
    cases w with
    | vz => exact small i y hy
    | vs x => exact full.inside _ _ x
  obtain ⟨j,e⟩ := full.cover v (fun w => extend y (G.row t i) (τ w)) (fun w => good (τ w))
  refine ⟨j,full.unique _ _ _ ?_,(e (ρ .vz)).trans (q i y hy .vz),e⟩
  intro z w
  exact (g j w).trans ((e (ρ (.vs w))).trans (q i y hy (.vs w)))

theorem fresh (full : G.Full K h) (m : G.need u c) (e : G.ctx u = a :: G.ctx t) :
    G.Local K h t a c := by
  apply free
  apply fits_of_retract full (fun _ _ p => p)
  refine ⟨u,m,?_⟩
  have iso (Γ Δ : Ctx) (he : Γ = Δ) :
      ∃ (ρ : Ren Δ Γ) (τ : Ren Γ Δ), ∀ {z}, ∀ w : Var Δ z, τ (ρ w) = w := by
    subst Δ
    exact ⟨fun x => x,fun x => x,fun _ => rfl⟩
  obtain ⟨ρ,τ,p⟩ := iso _ _ e
  exact ⟨ρ,τ,fun i y _ _ w => congrArg (extend y (G.row t i)) (p w)⟩

def Interpolates (G : Chart F b) (K : Sig) (h : 2 ≤ d) (t : G.State) (a c : Ty)
    (r : Nat) :=
  ∀ f : Fin (G.n t) → F.Value (a ⇒ c), (∀ i, Inside F K h (a ⇒ c) (f i)) →
    (∀ l : List (Fin (G.n t) × F.Value a), l.length ≤ r →
      (∀ i y, (i,y) ∈ l → Inside F K h a y) →
      G.Body K h t a c f (fun i y => (i,y) ∈ l)) →
    G.Body K h t a c f (fun _ y => Inside F K h a y)

theorem bounded (full : G.Full K h) {r : Nat} (ip : G.Interpolates K h t a c r)
    (m : ∀ l : List (Fin (G.n t) × F.Value a), l.length ≤ r →
      (∀ i y, (i,y) ∈ l → Inside F K h a y) →
      G.RetractsOn t a c (fun i y => (i,y) ∈ l)) :
    G.Local K h t a c := by
  intro f p q
  exact ip f p fun l len good => q _ (fits_of_retract full good (m l len good))

end Chart
end Matching.Samples
