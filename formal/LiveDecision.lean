import Compact

/-! A total decision for the existence of a solution with at most n
    distinct free function variables at the root of each open subterm. -/
namespace Matching.Live

open Ground Saturation

variable {Γ Δ : Ctx} {a b : Ty} {n m j : Nat} {K : Sig} {P : Problem} {k : Bool}

theorem trans {t u : Tm Γ a} (h : refs u ⊆ refs t)
    (p : Agree (frame P.rhs) t u) (r : Replacement P n j u k) :
    Replacement P n j t k := by
  obtain ⟨v,l,g,d,w,z,e⟩ := r
  exact ⟨v,l,g,d,w,fun _ m => h (z m),Ground.chain p e⟩

theorem pump (z : Stops P n j) (t : Tm Γ a) (ctx : Γ ⊆ P.palette)
    (ad : Admitted (problemMenu P m) t) (l : Form t k) (g : Uses P.alphabet t)
    (w : narrow n t = true) : Replacement P n j t k := by
  induction t generalizing k with
  | var | con => exact snap z ctx (menu_type ad) _ w l g (Nat.succ_le_succ (Nat.zero_le _))
  | @app Γ a b f t left right =>
    have q : Head (.app f t) := by
      cases k with
      | false => exact l
      | true => cases (show Long (.app f t) from l); assumption
    cases q with
    | app hf ht =>
      have len := root w
      simp only [narrow,Bool.and_eq_true] at w
      obtain ⟨u,lu,gu,du,wu,su,eu⟩ := left (k := false) ctx ad.2.1 hf g.1 w.2.1
      obtain ⟨v,lv,gv,dv,wv,sv,ev⟩ := right (k := true) ctx ad.2.2 ht g.2 w.2.2
      have s : refs (.app u v) ⊆ refs (.app f t) := by
        rw [refs,refs]
        intro i h
        exact List.mem_append.mpr ((List.mem_append.mp h).imp (fun h => su h) (fun h => sv h))
      have w' : narrow n (.app u v) = true := by
        simp only [narrow,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨Nat.le_trans (width_mono s) len,wu,wv⟩
      have l' : Form (.app u v) k := by
        cases k with
        | false => exact Head.app lu lv
        | true =>
          cases (show Long (.app f t) from l)
          exact Long.base (.app lu lv)
      exact trans s (Ground.app eu ev)
        (snap z ctx (menu_type ad) _ w' l' ⟨gu,gv⟩
          (Nat.max_le.mpr ⟨Nat.le_succ_of_le du,Nat.succ_le_succ dv⟩))
  | @lam a Γ b t ih =>
    cases k with
    | false => cases (show Head (.lam t) from l)
    | true =>
      cases (show Long (.lam t) from l) with
      | lam h =>
        have ca := (palette_closed (menu_type ad)).1
        have c : a :: Γ ⊆ P.palette := by
          intro u i
          rcases List.mem_cons.mp i with rfl | e
          · exact ca
          · exact ctx e
        obtain ⟨u,lu,gu,du,wu,su,eu⟩ := ih (k := true) c ad.2 h g ((Bool.and_eq_true _ _).mp w).2
        have s : refs (.lam u) ⊆ refs (.lam t) := by
          intro i p
          obtain ⟨x,y⟩ := List.mem_filter.mp p
          exact List.mem_filter.mpr ⟨su x,y⟩
        have w' : narrow n (.lam u) = true :=
          (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Nat.le_trans (width_mono s) (root w)),wu⟩
        exact trans s (Ground.lam eu)
          (snap z ctx (menu_type ad) _ w' (Long.lam lu) gu (Nat.succ_le_succ du))

def small (n : Nat) : {Γ : Ctx} → Sub Γ [] → Bool
  | [], _ => true
  | _ :: _, σ => narrow n (σ .vz) && small n (fun i => σ (.vs i))

theorem small_iff {σ : Sub Γ []} : small n σ = true ↔
    ∀ {a} (i : Var Γ a), narrow n (σ i) = true := by
  induction Γ with
  | nil => exact ⟨(fun _ _ i => nomatch i), fun _ => rfl⟩
  | cons a Γ ih =>
    rw [small,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨x,y⟩ b i
      cases i with
      | vz => exact x
      | vs i => exact y i
    · exact fun q => ⟨q .vz, fun i => q (.vs i)⟩

def Available (P : Problem) (n : Nat) (σ : Sub Γ []) :=
  ∀ {a} (i : Var Γ a), Long (σ i) ∧ Uses P.alphabet (σ i) ∧ narrow n (σ i) = true

def Admits (P : Problem) (n : Nat) := ∃ σ, Solves P σ ∧ Available P n σ

theorem shrink (z : Stops P n j) (σ : Sub Γ []) (m : Γ ⊆ P.palette) (h : Available P n σ) :
    ∃ τ : Sub Γ [], Good P.alphabet j τ ∧ small n τ = true ∧
      ∀ {a} (x : Var Γ a), Agree (frame P.rhs) (σ x) (τ x) := by
  induction Γ with
  | nil =>
    refine ⟨empty,?_,rfl,?_⟩ <;> intro a i <;> cases i
  | cons a Γ ih =>
    obtain ⟨τ,g,w,q⟩ := ih (fun i => σ (.vs i)) (fun _ i => m (List.mem_cons_of_mem _ i))
      (fun i => h (.vs i))
    obtain ⟨l,u,k⟩ := h .vz
    have ad := (binder_menu (n := height (σ .vz)) (σ .vz) u (by simp) (by simp)).1
      l (m List.mem_cons_self)
    obtain ⟨v,lv,gv,dv,wv,_,ev⟩ := pump z (σ .vz) (by simp) ad (k := true) l u k
    refine ⟨push v τ,?_,(Bool.and_eq_true _ _).mpr ⟨wv,w⟩,?_⟩
    · intro b i
      cases i with
      | vz => exact ⟨lv,gv,dv⟩
      | vs i => exact g i
    · intro b i
      cases i with
      | vz => exact ev
      | vs i => exact q i

def solve (P : Problem) (n : Nat) :=
  (choices P.alphabet (limit P n) P.unknowns).any fun σ =>
    small n σ && check (sub σ P.lhs) P.rhs

theorem solve_iff (P : Problem) (n : Nat) : solve P n = true ↔ Admits P n := by
  simp only [solve,List.any_eq_true,Bool.and_eq_true,check_iff]
  constructor
  · rintro ⟨σ,u,w,e⟩
    refine ⟨σ,e,?_⟩
    intro a i
    obtain ⟨l,g,_⟩ := choices_iff.mp u i
    exact ⟨l,g,small_iff.mp w i⟩
  · rintro ⟨σ,s,h⟩
    obtain ⟨j,d,z⟩ := stable P n
    obtain ⟨τ,g,w,q⟩ := shrink z σ (fun a i => List.mem_flatMap.mpr
      ⟨a,List.mem_append_left _ i,a.mem_pieces⟩) h
    exact ⟨τ,choices_iff.mpr (Good.mono g d),w,Ground.replace s q⟩

theorem decision (bound : Problem → Nat) (h : ∀ P, Solvable P → Admits P (bound P))
    (P : Problem) : solve P (bound P) = true ↔ Solvable P := by
  rw [solve_iff]
  exact ⟨fun ⟨σ,s,_⟩ => ⟨σ,s⟩,h P⟩

end Matching.Live
