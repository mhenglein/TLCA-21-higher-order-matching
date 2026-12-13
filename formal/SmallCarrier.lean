import PathFactor

/-! In the full model with two points at each atom, five distinct
    binary operations cannot have five distinct unary codes. -/
namespace Matching.PathWords
open Matching.Examples

def bits (f : Bool → Bool) := (f false,f true)

theorem some_same (p q r s t : Bool × Bool) :
    p = q ∨ p = r ∨ p = s ∨ p = t ∨ q = r ∨ q = s ∨ q = t ∨
    r = s ∨ r = t ∨ s = t := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  obtain ⟨e,f⟩ := r
  obtain ⟨g,h⟩ := s
  obtain ⟨i,j⟩ := t
  revert a b c d e f g h i j
  decide

theorem collision (u : (Bool → Bool → Bool) → Bool → Bool)
    (v : (Bool → Bool) → Bool → Bool → Bool) (h : ∀ f, v (u f) = f) : False := by
  let w (f : Bool → Bool → Bool) := bits (u f)
  have separate {f g : Bool → Bool → Bool} (e : w f = w g) : f = g := by
    have x : u f = u g := by
      funext b
      cases b
      · exact congrArg Prod.fst e
      · exact congrArg Prod.snd e
    exact (h f).symm.trans ((congrArg v x).trans (h g))
  let showAt {f g : Bool → Bool → Bool} (e : w f = w g) (x y : Bool) :=
    congrFun (congrFun (separate e) x) y
  rcases some_same (w (fun _ _ => false)) (w (fun _ _ => true))
    (w (fun x _ => x)) (w (fun _ y => y)) (w (fun x _ => !x)) with
      e | e | e | e | e | e | e | e | e | e
  · cases showAt e false false
  · cases showAt e true false
  · cases showAt e false true
  · cases showAt e false false
  · cases showAt e false false
  · cases showAt e false false
  · cases showAt e true false
  · cases showAt e false true
  · cases showAt e false false
  · cases showAt e false false

theorem two_to_one : ¬ Retract (B ⇒ B ⇒ A) (B ⇒ A) := by
  rintro ⟨Γ,f,g,h⟩
  let e : Assignment Cellular.Bits Γ := fun {a} _ => Cellular.zero a
  have k := h.semantic Cellular.off e
  apply collision (eval Cellular.off e f) (eval Cellular.off e g)
  intro x
  have y := congrFun k x
  simp only [composite,ident,eval,eval_ren,shift,extend] at y
  exact y

end Matching.PathWords
