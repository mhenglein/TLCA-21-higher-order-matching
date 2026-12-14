import VisitSimple

namespace Matching.Visit

open Ground (expense)
open Matching.Callback (blockFee)
open Profile (Callback Relay)

variable {Γ Δ : Ctx} {ρ : Ren Γ Δ} {M : Nat} {A : Sig} {a b : Ty}

theorem basic (v : Symbols A) (t : Tm Δ a) (g : Uses A t) (h : Setup M ρ) :
    (Long t → a.order ≤ 3 → Cheap M ρ t) ∧
    (Head t → Ready M ρ t ∧ Free M ρ t) := by
  induction t with
  | var j => exact ⟨fun _ _ _ _ => .stop rfl,fun _ => ⟨h j,fun _ => .stop rfl⟩⟩
  | con j => exact ⟨fun _ _ _ _ => .stop rfl,fun _ => ⟨.low (v _ _ g),fun _ => .stop rfl⟩⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l o c n
    cases l with
    | lam p =>
      obtain ⟨u,w⟩ := Nat.max_le.mp o
      change blockFee b + Ground.charge a ≤ c at n
      exact .lam (by omega) ((ih g (h.more (Nat.le_of_succ_le_succ u))).1 p w _ (by omega))
  | @app Δ a b f t lf rt =>
    have aux (p : Head (.app f t)) : b.order ≤ 3 ∧ Free M ρ (.app f t) := by
      cases p with
      | app x y =>
        obtain ⟨r,k⟩ := (lf g.1 h).2 x
        cases r with
        | low w =>
          obtain ⟨m,n⟩ := Nat.max_le.mp w
          have o : a.order ≤ 2 := Nat.le_of_succ_le_succ m
          refine ⟨n,fun c => ?_⟩
          rcases Nat.le_total (expense t) (expense f) with l|l
          · exact .left l (k _)
          · exact .right l ((rt g.2 h).1 y (Nat.le_succ_of_le o) c
              (by rw [inexpensive o]; exact Nat.zero_le _))
        | @high i n j l =>
          refine ⟨Nat.le_add_right 1 2, fun c =>
            .mark (k := n) (b := .atom i) (x := t) (.var j) .stop
              (Nat.max_le.mpr ⟨Nat.zero_le _,Nat.le_refl _⟩)
              ((rt g.2 h).1 y (callback i n).1 _ ?_)⟩
          rw [(callback i n).2]
          omega
    refine ⟨?_,fun e => ⟨.low (aux e).1,(aux e).2⟩⟩
    intro l _ c _
    cases l with | base p => exact (aux p).2 c

theorem zero {P : Problem} {a : Ty} (s : Symbols P.alphabet)
    (h : Setup (StretchOps.maximum P) (sameΓ (Γ := TraceCut.params a []))) :
    Restarts P a 0 := by
  intro t l g ps _ _ _
  obtain ⟨u,r,k,v,e⟩ := minimum ps l g
  exact ⟨u,r,k,v,e,(basic s u k h).1 r (Nat.le_add_right 1 2) _ (Nat.zero_le _)⟩

end Matching.Visit
