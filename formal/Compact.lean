import Trim

namespace Matching.Live
open Ground Saturation

variable {Γ Δ : Ctx} {a b : Ty} {n j : Nat} {K : Sig} {P : Problem} {k : Bool}

theorem backwards (v : Tm Δ a) (ρ : Ren Δ Γ) (g : Uses K (ren ρ v)) :
    Uses K v ∧ (Long (ren ρ v) → Long v) ∧ (Head (ren ρ v) → Head v) := by
  induction v generalizing Γ with
  | var i =>
    refine ⟨trivial,?_,fun _ => .var _⟩
    rw [ren]
    intro h
    cases h
    exact .base (.var _)
  | con i =>
    rw [ren]
    refine ⟨g,?_,fun _ => .con _⟩
    intro h
    cases h
    exact .base (.con _)
  | lam t ih =>
    obtain ⟨p,q,_⟩ := ih (rlift ρ) g
    rw [ren]
    refine ⟨p,?_,by intro h; cases h⟩
    intro h
    cases h with
    | lam h => exact .lam (q h)
  | app f t l r =>
    rw [ren] at g ⊢
    obtain ⟨x,_,p⟩ := l ρ g.1
    obtain ⟨y,q,_⟩ := r ρ g.2
    have z : Head (.app (ren ρ f) (ren ρ t)) → Head (.app f t) := by
      intro h
      cases h with
      | app hf ht => exact .app (p hf) (q ht)
    refine ⟨⟨x,y⟩,?_,z⟩
    intro h
    cases h with
    | base h => exact .base (z h)

theorem simple_shape (v : Tm Γ a) {σ : Sub Γ Δ} (s : Simple σ)
    (g : Uses K v) (l : Form v k) :
    Form (sub σ v) k ∧ Uses K (sub σ v) ∧ depth (sub σ v) = depth v := by
  induction v generalizing Δ k with
  | var x => exact atom_leaf s x l
  | @con Γ a i =>
    refine ⟨?_,g,rfl⟩
    cases k with
    | false => exact Head.con _
    | true =>
      cases (show Long (.con i : Tm Γ a) from l)
      exact Long.base (.con _)
  | lam t ih =>
    cases k with
    | false => cases (show Head (.lam t) from l)
    | true =>
      cases (show Long (.lam t) from l) with
      | lam p =>
        obtain ⟨q,h,e⟩ := ih (k := true) (simple_lift s _) g p
        exact ⟨Long.lam q,h,congrArg (· + 1) e⟩
  | app f t l' r =>
    have z : Head (.app f t) := by
      cases k with
      | false => exact l
      | true => cases (show Long (.app f t) from l); assumption
    cases z with
    | app hf ht =>
      obtain ⟨p,gf,df⟩ := l' (k := false) s g.1 hf
      obtain ⟨q,gt,dt⟩ := r (k := true) s g.2 ht
      refine ⟨?_,⟨gf,gt⟩,by rw [sub,depth,depth,df,dt]⟩
      cases k with
      | false => exact Head.app p q
      | true =>
        cases (show Long (.app f t) from l)
        exact Long.base (.app p q)

def Seen (P : Problem) (n j : Nat) (r : Row (frame P.rhs)) :=
  r.1 ∈ problemMenu P (widthCap P n) ∧
    ∃ v : Tm r.1.1 r.1.2, Form v r.2.1 ∧ Uses P.alphabet v ∧ depth v ≤ j ∧
      narrow n v = true ∧ behavior (frame P.rhs) v = r.2.2

def Stops (P : Problem) (n j : Nat) :=
  ∀ r, Seen P n (j+1) r → Seen P n j r

theorem stable (P : Problem) (n : Nat) : ∃ j ≤ limit P n, Stops P n j := by
  apply stabilizes (allRows (frame P.rhs) (problemMenu P (widthCap P n))) (Seen P n)
  · rintro i r ⟨m,v,l,g,d,w,e⟩
    exact ⟨m,v,l,g,Nat.le_succ_of_le d,w,e⟩
  · rintro i r ⟨m,v,l,g,d,_,e⟩
    exact listed (n := i) (K := P.alphabet) ⟨m,v,l,g,d,e⟩

def Replacement (P : Problem) (n j : Nat) (t : Tm Γ a) (k : Bool) :=
  ∃ v : Tm Γ a, Form v k ∧ Uses P.alphabet v ∧ depth v ≤ j ∧
    narrow n v = true ∧ refs v ⊆ refs t ∧ Agree (frame P.rhs) t v

theorem snap_small (z : Stops P n j) (ctx : Γ ⊆ P.palette) (h : (higher Γ).length ≤ n)
    (m : a ∈ P.palette) (v : Tm Γ a) (w : narrow n v = true)
    (l : Form v k) (g : Uses P.alphabet v) (d : depth v ≤ j+1) :
    ∃ u : Tm Γ a, Form u k ∧ Uses P.alphabet u ∧ depth u ≤ j ∧
      narrow n u = true ∧ Agree (frame P.rhs) v u := by
  obtain ⟨Θ,r,_,σ,ρ,s,p⟩ := fit (t := v) ctx h m
  obtain ⟨ls,gs,ds⟩ := simple_shape v s g l
  have e : Seen P n (j+1) (row (frame P.rhs) (sub σ v) k) :=
    ⟨menu_mem r.1 r.2 m,_,ls,gs,Nat.le_trans (Nat.le_of_eq ds) d,subs v s w,rfl⟩
  obtain ⟨_,u,lu,gu,du,wu,eu⟩ := z _ e
  change Tm Θ a at u
  have q : Agree (frame P.rhs) (sub σ v) u := by
    change behavior (frame P.rhs) u = behavior (frame P.rhs) (sub σ v) at eu
    intro x y xy
    change Eqv _ _ (behavior _ (sub σ v) x) (behavior _ u y)
    rw [eu]
    exact itself _ _ _ _ xy
  obtain ⟨gu',du',p',q'⟩ := ren_shape u ρ gu
  exact ⟨_,by cases k; exact q' lu; exact p' lu,gu',Nat.le_trans (Nat.le_of_eq du') du,
    ren_narrow _ _ wu,chain p (weaken q ρ)⟩

theorem snap (z : Stops P n j) (ctx : Γ ⊆ P.palette) (m : a ∈ P.palette)
    (t : Tm Γ a) (w : narrow n t = true)
    (l : Form t k) (g : Uses P.alphabet t) (d : depth t ≤ j+1) : Replacement P n j t k := by
  obtain ⟨Δ,subctx,len,ρ,c,h,ψ,e⟩ := select Γ (active t)
  obtain ⟨v,rfl⟩ := pull t (ρ := ρ)
    (fun i p => c i (p.imp_right mem.mpr))
  have u := root w
  have l' : Form v k := by
    cases k
    · exact (backwards _ _ g).2.2 l
    · exact (backwards _ _ g).2.1 l
  have g' := (backwards _ _ g).1
  rw [(ren_shape _ _ g').2.1] at d
  rw [← as_ren] at w
  have w' := reflect v (simple_ren ρ) (recovered e) w
  obtain ⟨o,lo,go,do',wo,p⟩ := snap_small z (fun _ i => ctx (subctx i))
    (Nat.le_trans len u) m v w' l' g' d
  obtain ⟨go',eq,pl,ph⟩ := ren_shape o ρ go
  exact ⟨_,by cases k; exact ph lo; exact pl lo,go',Nat.le_trans (Nat.le_of_eq eq) do',
    ren_narrow _ _ wo,fun _ u => mem.mp (inside o h u),weaken p ρ⟩

end Matching.Live
