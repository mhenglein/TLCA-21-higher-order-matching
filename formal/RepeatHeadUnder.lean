import RepeatHeadPatch

namespace Matching.RepeatHead

open Profile (Mask full enable left)
open Saturation (Form)
open Star (U)

variable {Γ : Ctx} {A : Sig} {s : Seen Γ} {d n i : Nat} {q : Bool}
  {a b : Ty} {t : Tm Γ (.atom i)} {u : Patch Γ (.atom i)} {x : Var Γ (U i)}

def wrap (v : Patch (a :: Γ) b) : Patch Γ (a ⇒ b) where
  edit m := .lam (v.edit m)
  out m e w := fun z => v.out m (extend z e) (lift w)

theorem Plan.lam {f : Tm (a :: Γ) b} {g : Patch (a :: Γ) b}
    (h : Plan A (fresh s) d n true f g) :
    Plan A s d n true (.lam f) (wrap g) := by
  constructor
  · simp only [wrap,h.all]
  · intro L
    obtain ⟨l,y,j⟩ := h.save L
    exact ⟨Long.lam l,y,j⟩
  · intro m e w p
    exact funext fun z => h.agree m _ _ (p.under z)
  · intro Δ e w p r
    apply Built.close (a := a) (b := b)
    refine h.make _ (fun m g => lift (w m (pull shift g))) (p.add a) ?_
    intro _ j k
    cases j with
    | vz => exact .same _ _
    | vs y => exact (r y k).ren shift

def first (x : Var Γ (U i)) (d n : Nat) (u : Patch Γ (.atom i)) : Patch Γ (.atom i) where
  edit m := .app (.var x) (u.edit m)
  out m e w := e x (u.out m e (slot w x (install m (e x) (List.range (d+n)))))

theorem Plan.first (p : Plan A (note s x) d n true t u) :
    Plan A s d n q (.app (.var x) t) (RepeatHead.first x d n u) := by
  constructor
  · simp only [RepeatHead.first,p.all]
  · intro L
    obtain ⟨l,y,j⟩ := p.save L
    refine ⟨Visit.ends (.base (.app (.var _) l)),⟨trivial,y⟩,?_⟩
    dsimp only [RepeatHead.first]
    rw [Visit.both_sizes,Visit.both_sizes]
    omega
  · intro m e w h
    exact congrArg (e x) (p.agree _ _ _ (h.set x))
  · intro Δ e w r b
    let f : Box Δ := fun m g v => u.out m (e m g) (slot (w m g) x v)
    refine guard (r x) (f := f) ?_ (List.range (d+n))
    intro Ω ρ v z
    exact p.make (fun m g => e m (pull ρ g)) (fun m g => slot (w m (pull ρ g)) x (v m g))
      (fun j => (r j).ren ρ) (b.set x ρ v z)

end Matching.RepeatHead
