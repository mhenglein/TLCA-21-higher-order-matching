import FixedForest

/-! A solution for a small normal tree can be replaced by a constant
function whose value is one of that tree's subtrees. We prove this
under all binders, even if the old solution contains other symbols. -/
namespace Matching.Fixed.Forest

open Scan (O D P One)
open Adversary.Trim (C one)
open HOM.PCP (Input Solution)
variable {Γ Δ : Ctx} {S T : Ty}

def Pass : (a : Ty) → (Goal → Tm [] a) → Tm [] a → Prop
  | .atom i, f, u => ∀ t, Small t → Conv u (lit i t) →
      ∃ b ∈ subs t, Conv (f b) (lit i t)
  | a ⇒ b, f, u => ∀ x y, Pass a x y →
      Pass b (fun t => .app (f t) (x t)) (.app u y)

theorem convert {f g : Goal → Tm [] S} {v w : Tm [] S}
    (h : Pass S f v) (l : ∀ t, Conv (g t) (f t)) (r : Conv w v) : Pass S g w := by
  induction S with
  | atom =>
    intro t s e
    obtain ⟨b,k,a⟩ := h t s (r.symm.trans e)
    exact ⟨b,k,(l b).trans a⟩
  | arr _ _ _ ih =>
    intro x y e
    exact ih (h _ _ e) (fun t => Conv.app (l t) (.refl _)) (Conv.app r (.refl _))

theorem pass_a : Pass O (fun _ => base) base :=
  fun t _ k => ⟨t,subs_self _,k⟩

theorem pass_c : Pass D (fun _ => succ) succ := by
  intro x y p t s e
  obtain ⟨u,rfl,k⟩ := c_inv y t e
  obtain ⟨b,d,a⟩ := p u s k
  exact ⟨b,.tail _ d,.app (.refl _) a⟩

theorem pass_p : Pass P (fun _ => .con 2) (.con 2) := by
  intro x y p v w r t s e
  obtain ⟨left,right,rfl,k,l⟩ := p_inv y w t e
  obtain ⟨rfl,rfl⟩ := s
  obtain ⟨i,hi,e₁⟩ := p .a trivial k
  obtain ⟨j,hj,e₂⟩ := r .a trivial l
  have u : i = .a := List.mem_singleton.mp hi
  have z : j = .a := List.mem_singleton.mp hj
  subst i j
  exact ⟨.a,.tail _ (.head _),Scan.pair_iff.mpr ⟨e₁,e₂⟩⟩

theorem pass_symbol (a : Ty) (i : Nat) (h : (a,i) ∈ alphabet) :
    Pass a (fun _ => .con i) (.con i) := by
  simp [alphabet] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact pass_a
  · exact pass_c
  · exact pass_p

def constant : (a : Ty) → Goal → Tm [] a
  | .atom i, t => lit i t
  | _ ⇒ b, t => .lam (sub empty (constant b t))

theorem constant_applied (t : Goal) (v : Tm [] S) :
    Conv (.app (constant (S ⇒ T) t) v) (constant T t) := by
  apply Conv.trans (Conv.beta _ _)
  rw [weaken_close]
  exact .refl _

theorem pass_constant (v : Tm [] S) : Pass S (constant S) v := by
  induction S with
  | atom => exact fun t _ _ => ⟨t,subs_self _,.refl _⟩
  | arr _ b _ ih =>
    intro x y _
    exact convert (ih (.app v y)) (fun t => constant_applied t (x t)) (.refl _)

end Matching.Fixed.Forest
