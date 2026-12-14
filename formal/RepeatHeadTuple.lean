import RepeatHead

/-! Give different solution components disjoint ranges of indices.
The same component still shares its range across all calls. -/
namespace Matching.RepeatHead

open Profile (Mask full enable left)
open Visit (size)

def total (fee : ∀ {a}, Tm [] a → Nat) : {Γ : Ctx} → Sub Γ [] → Nat
  | [], _ => 0
  | _ :: _, σ => fee (σ .vz) + total fee (fun x => σ (.vs x))

def Clean (A : Sig) (σ : Sub Γ []) :=
  ∀ {a} (x : Var Γ a), Long (σ x) ∧ Uses A (σ x)

def values (τ : Mask → Sub Γ []) : State [] Γ :=
  fun m e {_} x => eval rigid e (τ m x)

structure Bundle (A : Sig) (σ : Sub Γ []) (d : Nat) (τ : Mask → Sub Γ []) : Prop where
  full_set : (fun a (x : Var Γ a) => τ full x) = @σ
  ready : Ready (values τ)
  clean : ∀ L, Clean A (τ (enable L))
  bound : ∀ L, total size (τ (enable L)) + total count σ + left L (d + total count σ)
      ≤ total size σ + left L d

variable {Γ : Ctx} {A : Sig} {a : Ty} {d : Nat}

theorem build (σ : Sub Γ []) (c : Clean A σ) (d : Nat) :
    ∃ τ, Bundle A σ d τ := by
  induction Γ generalizing d with
  | nil =>
    refine ⟨fun _ => empty,empty_unique _ _,?_,?_,fun _ => Nat.le_refl _⟩
    · intro _ x; cases x
    · intro _ _ x; cases x
  | cons a Γ ih =>
    let t := σ .vz
    obtain ⟨u,p⟩ := tree (q := true) (c .vz).1 (c .vz).2 clear d
    obtain ⟨τ,w⟩ := ih (fun x => σ (.vs x)) (fun x => c (.vs x)) (d + count t)
    refine ⟨fun m => push (u.edit m) (τ m),?_,?_,?_,?_⟩
    · funext _ x
      cases x with
      | vz => exact p.all
      | vs x => exact congrFun (congrFun w.full_set _) x
    · intro _ x
      cases x with
      | vs x => exact w.ready x
      | vz =>
        have g := p.make (Δ := []) (fun _ e => e) (fun _ _ {_} _ _ => id)
          (fun x => .var _) (fun _ _ => .same _ _)
        exact g.same_as fun m e => (p.agree m e _ (fun _ h => nomatch h)).symm
    · intro L _ x
      cases x with
      | vz => exact ⟨(p.save L).1,(p.save L).2.1⟩
      | vs x => exact w.clean L x
    · intro L
      have b := w.bound L
      have m := (p.save L).2.2
      let tail : Sub Γ [] := fun x => σ (.vs x)
      change size (u.edit (enable L)) + total size (τ (enable L)) +
        (count t + total count tail) + left L (d + (count t + total count tail)) ≤
        size t + total size tail + left L d
      change size (u.edit (enable L)) + count t + left L (d + count t) ≤ size t + left L d at m
      change total size (τ (enable L)) + total count tail +
        left L (d + count t + total count tail) ≤ total size tail + left L (d + count t) at b
      rw [← Nat.add_assoc d]
      omega

end Matching.RepeatHead
