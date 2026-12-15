import SelectorUseCut

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

open Saturation (Form)

def Has (A : Sig) (q : Bool) (t : Tm Γ a) :=
  ∀ (s : Seen Γ) (d : Nat), ∃ v, Plan A s d (tally t s) q (track t s) t v

variable {Γ : Ctx} {A : Sig} {a b : Ty} {s : Seen Γ} {x : Var Γ a}
  {q : Bool} {d : Nat} {r : Track Γ a}

theorem unchanged_head {t : Tm Γ a} (l : Head t) (g : Uses A t)
    (p : Checked s r (fun _ => t)) :
    Plan A s d 0 false r t (fun _ => t) :=
  ⟨rfl,fun _ => ⟨size t,Cost.plain ⟨_,.refl _,l,g,Nat.le_refl _⟩,Nat.le_refl _⟩,p⟩

theorem name (x : Var Γ a) (l : Form (.var x) q) : Has A q (.var x) := by
  intro s d
  suffices ∃ v, Plan A s d (repeats s x) false (atHead s x) (.var x) v by
    obtain ⟨v,k⟩ := this
    exact ⟨_,k.asForm (.var _) l⟩
  by_cases h : a.order = 2
  · cases c : s x with
    | some p =>
      simp only [repeats,atHead,h,c,Option.isSome_some,Option.isNone_some,true_and,ite_true,
        Bool.false_eq_true,ite_false]
      exact ⟨_,again h c⟩
    | none =>
      simp only [repeats,atHead,h,c,Option.isSome_none,Option.isNone_none,true_and,ite_true,
        Bool.false_eq_true,ite_false]
      exact ⟨_,unchanged_head (.var _) trivial (fun _ p => start x (Nat.le_of_eq h) p)⟩
  · simp only [repeats,atHead,h,false_and,ite_false]
    exact ⟨_,unchanged_head (.var _) trivial (fun _ p => .plain (p.all x))⟩

theorem constant {j : Nat} {t : Tm Γ a} (e : t = .con j) (l : Form t q)
    (g : Uses A t) : Has A q t := by
  subst t
  exact fun _ _ => ⟨_,(unchanged_head (.con _) g
    (r := .plain) (fun _ _ => .plain (safe_con _ _ _))).asForm (.con _) l⟩

end Matching.SelectorUse
