import SideClass

namespace Matching.Side

open Ground (expense)
open Visit (size positive both_sizes Valid Route Reserve)
open Matching.Callback (Batch blockFee)

/-- Record only the orders of the heads requiring restarts.
The chosen argument always attains the maximum expense. -/
inductive Path (M : Nat) : {Γ : Ctx} → {a : Ty} → Tm Γ a → List Nat → Prop
  | done {Γ i} {t : Tm Γ (.atom i)} : expense t ≤ M → Path M t []
  | lam {Γ a b rs} {t : Tm (a :: Γ) b} : Path M t rs → Path M (.lam t) rs
  | free {Γ i a rs} {t : Tm Γ (.atom i)} {x : Tm Γ a} :
      Select x t → a.order ≤ 2 → Path M x rs → Path M t rs
  | mark {Γ i a rs} {t : Tm Γ (.atom i)} {x : Tm Γ a} :
      Select x t → (∀ Δ (ρ : Ren Δ Γ), Old ρ → Marked ρ x t) →
      Path M x rs → Path M t rs
  | pay {Γ i a rs} {t : Tm Γ (.atom i)} {x : Tm Γ a} :
      Select x t → Charged t → Path M x rs → Path M t ((initial t).order :: rs)

variable {F : Frame} {M R : Nat} {A : Sig}

theorem follow_aux (n : Nat) {Γ : Ctx} {b : Ty} {t : Tm Γ b} (v : Valid F M A true t)
    (k : Scope A R Γ) (o : b.order ≤ R) (g : check false b = true) (w : sizeOf t < n) :
    ∃ rs, Path M t rs ∧ ∀ r ∈ rs, r ≤ R := by
  induction n generalizing Γ b with
  | zero => omega
  | succ n ih =>
    have l : Long t := v.form
    cases l with
    | @lam a Γ b t l =>
      obtain ⟨_,p,r⟩ := check_arr.mp g
      obtain ⟨u,h⟩ := Nat.max_le.mp o
      obtain ⟨_,w,z⟩ := ih v.lam (k.fresh (Nat.le_of_succ_le u) p) h r
        (by simp only [Tm.lam.sizeOf_spec] at w; omega)
      exact ⟨_,.lam w,z⟩
    | @base Γ i t l =>
      rcases Nat.lt_or_ge M (expense t) with m|m
      · obtain ⟨a,x,p⟩ := select l m
        obtain ⟨h,q,_⟩ := k.head l v.use
        have m₁ := p.valid v
        obtain ⟨rs,y,z⟩ := ih m₁ k (Nat.le_trans (Nat.le_of_lt p.rank) h) (p.slots k l v.use)
          (Nat.lt_of_lt_of_le p.smaller (Nat.le_of_lt_succ w))
        rcases Nat.lt_or_ge 3 (initial t).order with b|b
        · by_cases u : Charged t
          · exact ⟨_,.pay p u y,fun _ e => (List.mem_cons.mp e).elim (fun j => j.symm ▸ h) (z _)⟩
          · have r : x ≠ spare Γ a := by
              intro e
              rw [p.equal,e,fee] at m
              exact Nat.not_lt_of_le m₁.scale.self.1 m
            exact ⟨rs,.mark p (regular p (.base l) b q r u) y,z⟩
        · have d := p.rank
          exact ⟨rs,.free p (by omega) y,z⟩
      · exact ⟨[],.done m,by simp⟩

end Matching.Side
