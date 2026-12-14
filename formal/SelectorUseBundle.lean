import SelectorUseTree

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

open RepeatHead (total Clean)
open Profile (enable left)

structure Bundle (A : Sig) (σ : Sub Γ []) (d : Nat) (τ : Env Γ []) : Prop where
  original : (fun a (x : Var Γ a) => τ full x) = @σ
  safe : ∀ {a} (x : Var Γ a), Safe 1 a (fun m => τ m x)
  shrink : ∀ L, ∃ υ : Sub Γ [], Clean A υ ∧
    (∀ {a} (i : Var Γ a), Conv (τ (enable L) i) (υ i)) ∧
    total size υ + total count σ + left L (d + total count σ)
      ≤ total size σ + left L d

variable {Γ : Ctx} {A : Sig}

theorem combine {a b c d f g h i j : Nat}
    (p : a+b+c ≤ d+f) (q : g+h+i ≤ j+c) : a+g+b+h+i ≤ d+j+f := by omega

theorem build (σ : Sub Γ []) (c : Clean A σ) (d : Nat) :
    ∃ τ, Bundle A σ d τ := by
  induction Γ generalizing d with
  | nil =>
    refine ⟨fun _ => empty,empty_unique _ _,(by intro _ i; cases i),?_⟩
    exact fun _ => ⟨empty,(by intro _ x; cases x),(by intro _ x; cases x),Nat.le_refl _⟩
  | cons a Γ ih =>
    let t := σ .vz
    obtain ⟨u,p⟩ := tree (q := true) (c .vz).1 (c .vz).2 clear d
    obtain ⟨τ,y⟩ := ih (fun x => σ (.vs x)) (fun x => c (.vs x)) (d + count t)
    refine ⟨fun m => push (u m) (τ m),?_,?_,?_⟩
    · funext _ x
      cases x with
      | vz => exact p.all
      | vs x => exact congrFun (congrFun y.original _) x
    · intro _ x
      cases x with
      | vz =>
        have k := p.safe (Δ := []) vars
        simp only [sub_id] at k
        exact k
      | vs x => exact y.safe x
    · intro L
      obtain ⟨v,e,h,g,w⟩ := p.simplify L
      obtain ⟨υ,j,k,b⟩ := y.shrink L
      refine ⟨push v υ,?_,?_,?_⟩
      · intro _ x
        cases x with
        | vz => exact ⟨h,g⟩
        | vs x => exact j x
      · intro _ x
        cases x with
        | vz => exact e
        | vs x => exact k x
      · change size v + count t + left L (d+count t) ≤ size t + left L d at w
        simp only [total,push,← Nat.add_assoc] at b ⊢
        exact combine w b

end Matching.SelectorUse
