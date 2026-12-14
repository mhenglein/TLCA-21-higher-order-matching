import LoftRankScope

namespace Matching.Loft.Rank

open Ground (expense)
open Side (initial literal Select)

/-- One path attaining the expense, recording every head above order
three. Only a constant can contribute a rigid step here. -/
inductive Lane : {Γ : Ctx} → {a : Ty} → Tm Γ a → List Nat → Prop
  | done {Γ i} {t : Tm Γ (.atom i)} : expense t = 0 → Lane t []
  | lam {Γ a b rs} {t : Tm (a :: Γ) b} : Lane t rs → Lane (.lam t) rs
  | low {Γ i a rs} {t : Tm Γ (.atom i)} {x : Tm Γ a} :
      Select x t → a.order ≤ 2 → Lane x rs → Lane t rs
  | rigid {Γ i a rs} {t : Tm Γ (.atom i)} {x : Tm Γ a} :
      Select x t → 3 < (initial t).order → literal t = true →
      Lane x rs → Lane t ((initial t).order :: rs)
  | call {Γ i a rs k} {j : Var Γ (a ⇒ .atom i)} {x : Tm Γ a} :
      Slots i a k → gate a = true → 3 < (a ⇒ .atom i).order →
      Lane x rs → Lane (.app (.var j) x) ((a ⇒ .atom i).order :: rs)

variable {A : Sig} {R : Nat}

theorem follow (n : Nat) {Γ : Ctx} {b : Ty} {t : Tm Γ b} (l : Long t) (g : Uses A t)
    (k : Scope A R Γ) (o : b.order ≤ R) (c : check false b = true) (w : sizeOf t < n) :
    ∃ rs, Lane t rs ∧ ∀ r ∈ rs, r ≤ R := by
  induction n generalizing Γ b with
  | zero => omega
  | succ n ih =>
    cases l with
    | @lam a Γ b u l =>
      obtain ⟨_,p,q⟩ := check_arr.mp c
      obtain ⟨d,e⟩ := Nat.max_le.mp o
      obtain ⟨_,v,y⟩ := ih l g (k.fresh (Nat.le_of_succ_le d) p) e q
        (by simp only [Tm.lam.sizeOf_spec] at w; omega)
      exact ⟨_,.lam v,y⟩
    | @base Γ i t l =>
      rcases Nat.eq_zero_or_pos (expense t) with d|d
      · exact ⟨[],.done d,by simp⟩
      obtain ⟨a,x,p⟩ := Side.select l d
      obtain ⟨h,_⟩ := k.head l g
      obtain ⟨v,u⟩ := p.terms l g
      obtain ⟨rs,y,z⟩ := ih v u k (Nat.le_trans (Nat.le_of_lt p.rank) h) (k.argument p l g)
        (Nat.lt_of_lt_of_le p.smaller (Nat.le_of_lt_succ w))
      rcases Nat.lt_or_ge 3 (initial t).order with b|b
      · have bound : ∀ r ∈ (initial t).order :: rs, r ≤ R :=
          fun _ e => (List.mem_cons.mp e).elim (fun j => j.symm ▸ h) (z _)
        refine ⟨_,?_,bound⟩
        by_cases e : literal t = true
        · exact .rigid p b e y
        cases k.high l b e with
        | bare j q => cases q
        | used j u s z =>
          cases p with
          | right => exact .call s z b y
          | left m => cases m
      · have m := p.rank
        exact ⟨rs,.low p (by omega) y,z⟩

end Matching.Loft.Rank
