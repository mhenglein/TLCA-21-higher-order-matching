import AdvProbeGuard

/-! Structural induction over arbitrary pure code, with a separate
substitution argument for the pointwise definability requirement. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

open Arena (Value Term)
variable {L : Language D} {H : Gates (Arena.Row D n)} {v : Value D n Γ a}

structure Basis (L : Language D) (G : Gates (Arena.Row D n)) : Prop where
  defines : ∀ {a} {u : Arena.Row D n → Model a}, L.atom a u → ∀ w, closed a (u w)
  uniform : ∀ {a I} {u : Arena.Row D n → Model a}, L.atom a u →
    Good G (I := I) a (fun z _ => u z.1)

theorem pointwise (p : Basis L H) (h : Data L a v) (w : Arena.Row D n) :
    ∃ t : Tm Γ a, ∀ e, eval dark e t = v w e := by
  induction h with
  | var i => exact ⟨.var i,fun _ => rfl⟩
  | con a => exact ⟨.con 0,fun _ => rfl⟩
  | atom k =>
    obtain ⟨t,q⟩ := p.defines k w
    refine ⟨sub empty t,fun e => ?_⟩
    rw [eval_sub]
    apply Eq.trans _ q
    congr 1
    funext _ i
    cases i
  | app _ _ f g =>
    obtain ⟨t,s⟩ := f
    obtain ⟨u,r⟩ := g
    exact ⟨.app t u,fun e => congr (s e) (r e)⟩
  | lam _ k =>
    obtain ⟨t,s⟩ := k
    exact ⟨.lam t,fun _ => funext fun _ => s _⟩

theorem intrinsic (p : Basis L H) (h : Data L a v) (w : Arena.Row D n) (e : Assignment Counts Γ)
    (k : ∀ {b} (i : Var Γ b), regular b (e i)) : regular a (v w e) := by
  obtain ⟨t,q⟩ := pointwise p h w
  let σ : Sub Γ [o,U] := fun i => Classical.choose (k i)
  refine ⟨sub σ t,?_⟩
  rw [eval_sub,← q]
  congr 1
  funext _ i
  exact Classical.choose_spec (k i)

theorem safe_data (p : Basis L H) (h : Data L a v)
    (e : Point (Arena.Row D n) I → Tape → Assignment Counts Γ)
    (k : ∀ {b} (i : Var Γ b), Safe H b (fun z t => e z t i)) :
    Safe H a (fun z t => v z.1 (e z t)) := by
  induction h with
  | var i => exact k i
  | con a => exact ⟨fun _ _ => ⟨.con 0,rfl⟩,bottom _⟩
  | atom q => exact ⟨fun _ _ => closed_regular (p.defines q _),p.uniform q⟩
  | app _ _ f g => exact (f e k).app (g e k)
  | @lam Γ a b u r ih =>
    refine ⟨fun z t => intrinsic p (Data.lam r) z.1 _ (fun i => (k i).localDef z t),?_⟩
    intro ρ x b g
    refine (ih (fun z t => extend (a := a) (x z t) (e z (t ∘ ρ))) ?_).good
    intro _ i
    cases i with
    | vz => exact ⟨b,g⟩
    | vs i => exact (k i).rename ρ

theorem term_closed (p : Basis L H) {u : Arena.Row D n → Model a} (q : Term L a u) (w : Arena.Row D n) :
    closed a (u w) := by
  obtain ⟨t,k⟩ := pointwise p q w
  exact ⟨t,k nil⟩

theorem safe_term (p : Basis L H) {u : Arena.Row D n → Model a} (q : Term L a u) :
    Safe H (I := I) a (fun z _ => u z.1) :=
  safe_data p q (fun _ _ => nil) (fun i => nomatch i)

end Matching.Adversary.Probe
