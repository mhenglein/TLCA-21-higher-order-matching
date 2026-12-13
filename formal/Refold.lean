import Width

namespace Matching.Ground

open Saturation

variable {P : Problem} {n m j : Nat} {Γ Δ : Ctx} {a b : Ty} {k : Bool} {K : Sig}

def Stops (P : Problem) (n j : Nat) :=
  ∀ r : Row (frame P.rhs),
    Seen P.alphabet (problemMenu P (widthCap P n)) (j+1) r →
    Seen P.alphabet (problemMenu P (widthCap P n)) j r

theorem atom_leaf {σ : Sub Γ Δ} (h : Simple σ) (x : Var Γ a)
    (l : Form (.var x) k) :
    Form (σ x) k ∧ Uses K (σ x) ∧ depth (σ x) = 1 := by
  rcases h x with ⟨y,e⟩ | ⟨i,rfl,e⟩
  · dsimp only at e
    rw [e]
    refine ⟨?_,trivial,rfl⟩
    cases k with
    | false => exact Head.var _
    | true => cases (show Long (.var x) from l); exact Long.base (.var _)
  · dsimp only at e
    rw [e]
    refine ⟨?_,Or.inr ⟨i,rfl,rfl⟩,rfl⟩
    cases k with
    | false => exact Head.con _
    | true => exact Long.base (.con _)

theorem refold (step : Stops P n j) (t : Tm Γ a)
    (g : Uses P.alphabet t) (mnu : Admitted (problemMenu P m) t)
    (k : Bool) (l : Form t k) (σ : Sub Γ Δ) (s : Simple σ) (r : Ready P n Δ)
    (d : (higher Δ).length + expense t ≤ n) :
    Represents (frame P.rhs) P.alphabet j (sub σ t) k := by
  induction t generalizing Δ k with
  | var x =>
    have mem := menu_mem r.1 r.2 (menu_type mnu)
    obtain ⟨p,q,u⟩ := atom_leaf (K := P.alphabet) s x l
    exact snap step mem _ p q (Nat.le_trans (Nat.le_of_eq u) (Nat.succ_le_succ (Nat.zero_le _)))
  | @con Γ a i =>
    have mem := menu_mem r.1 r.2 (menu_type mnu)
    have p : Form (.con i : Tm Δ a) k := by
      cases k with
      | false => exact Head.con _
      | true => cases (show Long (.con i : Tm Γ a) from l); exact Long.base (.con _)
    exact snap step mem _ p g (Nat.succ_le_succ (Nat.zero_le _))
  | @app Γ a b f t ihf iht =>
    have mem := menu_mem r.1 r.2 (menu_type mnu)
    have head : Head (.app f t) := by
      cases k with
      | false => exact l
      | true =>
        cases (show Long (.app f t) from l) with
        | base h => exact h
    cases head with
    | app hf ht =>
      rw [expense] at d
      obtain ⟨u,lu,gu,du,eu⟩ := ihf g.1 mnu.2.1 false hf σ s r (by omega)
      obtain ⟨v,lv,gv,dv,ev⟩ := iht g.2 mnu.2.2 true ht σ s r (by omega)
      have p : Form (.app u v) k := by
        cases k with
        | false => exact Head.app lu lv
        | true =>
          cases (show Long (.app f t) from l)
          exact Long.base (.app lu lv)
      obtain ⟨w,lw,gw,dw,ew⟩ := snap step mem _ p ⟨gu,gv⟩
        (Nat.max_le.mpr ⟨Nat.le_succ_of_le du,Nat.succ_le_succ dv⟩)
      exact ⟨w,lw,gw,dw,chain (app eu ev) ew⟩
  | @lam a Γ b t ih =>
    have mem := menu_mem r.1 r.2 (menu_type mnu)
    cases k with
    | false => cases (show Head (.lam t) from l)
    | true =>
      cases (show Long (.lam t) from l) with
      | lam ht =>
        obtain ⟨ma,mb⟩ := palette_closed (menu_type mnu)
        have c : a :: Δ ⊆ P.palette := by
          intro u h
          rcases List.mem_cons.mp h with rfl | z
          · exact ma
          · exact r.1 z
        rw [expense] at d
        have le : (higher (a :: Δ)).length + expense t ≤ n := by
          rw [higher_cons]; omega
        obtain ⟨Θ,y,z,δ,ρ,p,q⟩ := fit (t := sub (slift σ) t) c
          (Nat.le_trans (Nat.le_add_right _ _) le) mb
        obtain ⟨u,lu,gu,du,eu⟩ := ih g mnu.2 true ht _
          (simple_comp (simple_lift s a) p) y (by omega)
        rw [sub_sub] at q
        have e := chain q (weaken eu ρ)
        obtain ⟨gv,dep,lv,_⟩ := ren_shape u ρ gu
        have l' : Form (.lam (ren ρ u)) true := Long.lam (lv lu)
        obtain ⟨w,lw,gw,dw,ew⟩ := snap step mem _ l' gv
          (Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq dep) du))
        exact ⟨w,lw,gw,dw,chain (lam e) ew⟩

def limit (P : Problem) (n : Nat) :=
  cap (frame P.rhs) (problemMenu P (widthCap P n))

theorem repack (t : Tm [] a) (l : Long t) (g : Uses P.alphabet t)
    (mnu : Admitted (problemMenu P m) t) (d : expense t ≤ n) :
    ∃ u : Tm [] a, Bounded P.alphabet (limit P n) u ∧ Agree (frame P.rhs) t u := by
  let M := problemMenu P (widthCap P n)
  obtain ⟨j,le,step⟩ := stabilizes (allRows (frame P.rhs) M)
    (Seen P.alphabet M) (fun h => growing h) (fun h => listed h)
  have r : Ready P n [] := ⟨by simp,Nat.zero_le _⟩
  have s : Simple (vars (Γ := [])) := by intro _ x; cases x
  obtain ⟨u,p,q,h,e⟩ := refold (P := P) (n := n) step t g mnu true l vars s r
    (by simpa only [higher,List.length_nil,Nat.zero_add] using d)
  rw [sub_id] at e
  exact ⟨u,⟨p,q,Nat.le_trans h le⟩,e⟩

end Matching.Ground
