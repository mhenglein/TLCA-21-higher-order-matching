import SidePass

namespace Matching.Side

open Visit (Valid Route Reserve band sameΓ)
open Ground (expense)
open Matching.Callback (blockFee)
open StretchOps (count step_count)

variable {Γ : Ctx} {F : Frame} {M : Nat} {A : Sig} {a : Ty} {t : Tm Γ a}
  {rs : List Nat}

theorem Path.route (p : Path M t rs) (v : Valid F M A true t)
    (l : Least F A true t) : Current F M A t rs ∧ Pending F M t rs := by
  induction p with
  | done m =>
    apply finish (.done m) v l
    intro Δ ρ z d c _ _ w _
    exact ⟨trivial,fun _ => small (by omega)⟩
  | lam _ ih =>
    obtain ⟨k,h⟩ := ih v.lam l.enter
    exact ⟨k.under,h.under⟩
  | free k h p ih =>
    have e := (ih (k.valid v) (k.least l v.form v.use)).1
    apply finish (.free k h p) v l
    intro Δ ρ z d c o _ w y
    obtain ⟨m,u⟩ := e Δ ρ z d c o (Nat.le_succ_of_le h)
      (by rw [Visit.inexpensive h]; omega) (k.reserve y)
    exact ⟨m,fun b => k.route (u b)⟩
  | mark k h p ih =>
    have a := k.valid v
    have e := (ih a (k.least l v.form v.use)).1
    apply finish (.mark k h p) v l
    intro Δ ρ z d c o _ w y
    have r := h Δ ρ o
    have j := a.scale.self.1
    obtain ⟨m,u⟩ := e Δ ρ z d (c+M) o r.order (by omega) (r.reserve v y)
    exact ⟨m,fun b => r.route k (u b)⟩
  | pay k h p ih =>
    have a := k.valid v
    have e := (ih a (k.least l v.form v.use)).2
    apply finish (.pay k h p) v l
    intro Δ ρ z d c _ _ w y
    have j := a.scale.self.1
    have := y _ (.stop _ _)
    obtain ⟨m,u⟩ := e Δ ρ z d c (by omega) (by omega)
    exact ⟨m,fun b => k.route (u b)⟩

end Matching.Side
