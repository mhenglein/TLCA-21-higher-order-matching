import StretchBare

namespace Matching.StretchOps

open Callback (Labels Label stackL)
open Visibility

def extendE (e : Envs Γ) (x : Family a) : Envs (a :: Γ) :=
  fun k => extend (x k) (e k)

variable {Γ : Ctx} {a b : Ty} {e : Envs Γ} {B : Labels Γ} {R : Plan Γ}
  {x : Family a} {v : Option (Tm Γ a)} {z : Label (a :: Γ) a}

theorem cut_shift (l : Label Γ a) : cut (l.shifted (b := b)) = cut l := by cases l <;> rfl

theorem Permit.enter (h : Permit B R e)
    (p : ∀ n, Partial a (cut z && v.isNone)
      (fun k => if k = some n then
        (v.map (eval rigid (e k))).getD (x k) else x k)) :
    Permit (stackL B z) (extendPlan R v) (extendE e x) := by
  intro b j n
  cases j with
  | vz =>
    change Partial a (cut z && (v.map (ren (shift (a := a)))).isNone) _
    rw [Option.isNone_map]
    apply (congrArg (Partial _ _) _).mpr (p n)
    funext k
    simp only [obs,choose,extendPlan,extendE]
    split
    · cases v with
      | none => rfl
      | some t =>
        simp only [Option.map_some,Option.getD_some,eval_ren]
        rfl
    · rfl
  | vs j =>
    change Partial b (cut ((B j).shifted (b := a)) && ((R j).map (ren (shift (a := a)))).isNone) _
    rw [Option.isNone_map,cut_shift]
    apply (congrArg (Partial _ _) _).mpr (h j n)
    funext k
    simp only [obs,choose,extendPlan,extendE]
    split
    · cases R j with
      | none => rfl
      | some t =>
        simp only [Option.map_some,Option.getD_some,eval_ren]
        rfl
    · rfl

theorem Permit.bind (h : Permit B R e) (p : Partial a (cut (bound Γ a)) x) :
    Permit (under B a) (nextPlan R a) (extendE e x) := by
  apply h.enter
  intro n
  simp only [Option.isNone_none,Bool.and_true,Option.map_none,Option.getD_none,ite_self]
  exact p

theorem Permit.name (h : Permit B R e) (a : Ty) (n : Nat) :
    Permit (under B a) (nextPlan R a)
      (extendE e (a := a) (fun _ => (bridge a).up (fun _ => .var n))) := by
  apply h.bind
  unfold bound
  split
  · next p => exact ⟨Nat.le_succ_of_le p,(safe_reads_bare _).2 _ (bare_var a n)⟩
  · exact partial_bare (bare_var a n)

theorem Permit.low (h : Permit B R e) (p : a.order ≤ 3) (q : Safe a x) :
    Permit (under B a) (nextPlan R a) (extendE e x) := by
  apply h.bind
  rw [bound,dite_eq_left p]
  exact ⟨Nat.le_succ_of_le p,q⟩

end Matching.StretchOps
