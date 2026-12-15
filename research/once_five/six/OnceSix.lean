import SixPack

/-! The same Boolean algorithm is complete through order six.
The parameter telescope, neutral path and final search steps specialize
OncePoint, OncePath and OnceFive at the stronger one-tuple theorem. -/
namespace Matching.OnceSix
open OnceFive Ground Interpolation
open Visibility (heads)
variable {Γ Δ : Ctx} {a b T : Ty} {i j H : Nat} {P : Problem}

theorem parameters (Γ : Ctx) (m : domains Γ a ∈ P.palette)
    (o : (domains Γ a).order ≤ 6) :
    Γ ⊆ P.palette ∧ a ∈ P.palette ∧ (higher Γ).length + a.arity ≤ block P ∧
    a.order ≤ 6 ∧ ∀ {b} (_ : Var Γ b), b.order ≤ 5 := by
  induction Γ generalizing a with
  | nil =>
    exact ⟨by simp,m,by rw [higher,List.length_nil,Nat.zero_add]; exact le_peak (List.mem_map.mpr ⟨_,m,rfl⟩),o,by intro _ x; cases x⟩
  | cons t Γ ih =>
    obtain ⟨g,v,w,p,r⟩ := ih (a := t ⇒ a) m o
    obtain ⟨l,h⟩ := palette_closed v
    obtain ⟨d,e⟩ := Nat.max_le.mp p
    refine ⟨extendCtx g l,h,?_,e,?_⟩
    · rw [higher_cons]
      rw [Ty.arity] at w
      cases t <;> simp only [charge] <;> omega
    · intro b x
      cases x with
      | vz => omega
      | vs x => exact r x

theorem enclose (Γ : Ctx) {t : Tm Γ a} (z : Stable P (budget P H) j)
    (m : domains Γ a ∈ P.palette) (o : (domains Γ a).order ≤ 6)
    (v : Can P j t) : Can P j (close t) := by
  induction Γ generalizing a with
  | nil => exact v
  | cons b Γ ih =>
    obtain ⟨c,r,w,_⟩ := parameters Γ (a := b ⇒ a) m o
    have g : Room P (budget P H) Γ := by
      refine ⟨c,?_⟩
      rw [budget,Nat.succ_mul]
      omega
    exact ih m o (bind z g r v)

theorem one_tuple (z : Stable P (budget P H) j)
    (m : domains Γ (.atom i) ∈ P.palette) (o : (domains Γ (.atom i)).order ≤ 6)
    (A : Sub Γ Δ) (pure : ∀ {a} (x : Var Γ a), Uses [] (A x))
    (x : Tm [] (domains Γ (.atom i))) (l : Long x) (u : Uses [] x)
    (w : heads (nf (feed A (sub empty x))) ≤ H) :
    ∃ y : Tm [] (domains Γ (.atom i)), Can P j y ∧
      nf (feed A (sub empty y)) = nf (feed A (sub empty x)) := by
  obtain ⟨t,l',u',rfl⟩ := unpack_long Γ x l u
  have orig := open_feed t A
  rw [orig.same_nf] at w

  obtain ⟨s,K,p,e,n,k,q⟩ := essential A pure t u'
  obtain ⟨c,v,r,_,small⟩ := parameters Γ m o
  have g : Room P (budget P H) Γ := by
    refine ⟨c,?_⟩
    rw [budget,Nat.succ_mul]
    omega
  have loc : Locals Γ.length Γ := fun y =>
    ⟨small y,fun l => False.elim (Nat.not_le_of_lt y.lt l)⟩
  have charge : (higher Γ).length + fee P K 0 ≤ budget P H := by
    have h : left K 0 ≤ H := Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans k w)
    have h' := Nat.mul_le_mul_right (block P) h
    rw [budget,Nat.succ_mul]
    unfold fee
    omega
  have h := (bounded z s p n q loc g charge).1 v (by change 1 ≤ 4; decide)
    (by simpa only [slots,Ty.order,show (1 : Nat) ≤ 2 by decide,ite_true,Nat.add_zero] using charge)
  exact ⟨_,enclose Γ z m o h,((open_feed _ A).trans (e.trans orig.symm)).same_nf⟩

theorem end_call (z : Stable P (budget P H) j) (m : T ∈ P.palette) (o : T.order ≤ 6)
    {x : Tm [] T} (l : Long x) (u : Uses [] x)
    {f : Tm [] T → Tm Δ (.atom i)} (p : Prefix P j H x f) : Full P j H x f := by
  rcases p with h|⟨s,r,w⟩
  · cases h with
    | tuple A q => exact one_tuple z m o A q x l u
  · have e : (fun y => nf (f y)) = (fun y => s y Δ.length) := by
      funext y
      exact congrFun (r y : eval rigid reflectVars (f y) = s y) _
    unfold Full
    rw [e]
    exact w

theorem path (z : Stable P (budget P H) j) (m : T ∈ P.palette) (o : T.order ≤ 6)
    {x : Tm [] T} (l : Long x) (u : Uses [] x) (t : Tm Γ a)
    (g : Uses [] t) (e : count (code t) = 1) {r : Plug T Γ Δ} (h : Valid r) (w : 0 < Γ.length) :
    (Long t → Full P j H x (fun y => sub (r y) t)) ∧
    (Head t → Prefix P j H x (fun y => sub (r y) t)) := by
  induction t generalizing Δ with
  | var i =>
    have k : i.level = 0 := by simpa [code,count] using e
    have p : Prefix P j H x (fun y => sub (r y) (.var i)) := .inl ((h i).1 k)
    exact ⟨by intro v; cases v; exact end_call z m o l u p,fun _ => p⟩
  | con => cases e
  | lam t ih =>
    refine ⟨?_,by intro v; cases v⟩
    intro v
    cases v with
    | lam v =>
      have p := (ih g e (validLift h w) (Nat.zero_lt_succ _)).1 v
      intro b
      simp only [sub,lambdaCode,heads] at b
      obtain ⟨y,c,k⟩ := p b
      exact ⟨y,c,by simp only [sub,lambdaCode]; exact congrArg Code.lam k⟩
  | @app Γ a b f s left right =>
    have p (v : Head (.app f s)) : Prefix P j H x (fun y => sub (r y) (.app f s)) := by
      cases v with
      | app hf hs =>
        rw [code,count] at e
        simp only [sub]
        by_cases ef : count (code f) = 1
        · obtain ⟨v,c,d,_⟩ := idle s g.2 (by omega) h w
          simp only [d]
          exact nextArg ((left g.1 ef h w).2 hf) v c
        · obtain ⟨v,_,d,k⟩ := idle f g.1 (by omega) h w
          obtain ⟨_,a⟩ := k hf
          simp only [d]
          exact inArg ((right g.2 (by omega) h w).1 hs) a
    exact ⟨by intro v; cases v with | base hv => exact end_call z m o l u (p hv),p⟩

theorem complete (lhs : Tm [T] a) (rhs : Tm [] a)
    (o : T.order ≤ 6) (once : count (nf lhs) = 1)
    (p : symbols lhs ⊆ []) (q : symbols rhs ⊆ [])
    (h : Solvable ⟨[T],a,lhs,rhs⟩) : solve ⟨[T],a,lhs,rhs⟩ = true := by
  let P : Problem := ⟨[T],a,lhs,rhs⟩
  have m : T ∈ P.palette := List.mem_flatMap.mpr
    ⟨T,List.mem_append_left _ List.mem_cons_self,T.mem_pieces⟩
  obtain ⟨x,l,u,e⟩ := solution lhs rhs p q h
  obtain ⟨v,k,s,g⟩ := small_alphabet [] lhs
  rw [trim_fix p] at k
  rw [k.same_nf,(Tally.long_code v).1 s] at once
  obtain ⟨j,le,z⟩ := stop P (budget P (heads (nf rhs)))
  have r := (path z m o l u v g once (rootValid T) (Nat.zero_lt_succ _)).1 s
  have eq := ((k.symm.subst (root x)).trans e).same_nf
  obtain ⟨y,⟨t,w,f⟩,a'⟩ := r (Nat.le_of_eq (congrArg heads eq))
  have c : Solves P (root y) :=
    (k.subst (root y)).trans (conv_iff.mpr (a'.trans eq))
  have d : Solves P (root t) := by
    apply Ground.replace c
    intro b i
    change Var [T] b at i
    cases i with
    | vz => exact f
    | vs i => cases i
  refine List.any_eq_true.mpr ⟨root t,?_,check_iff.mpr d⟩
  exact List.mem_flatMap.mpr ⟨t,enumerated (grow w le),List.mem_map.mpr
    ⟨empty,List.mem_cons_self,rfl⟩⟩

def Single (P : Problem) :=
  (∃ T, P.unknowns = [T] ∧ T.order ≤ 6) ∧ count (nf P.lhs) = 1 ∧
    symbols P.lhs ⊆ [] ∧ symbols P.rhs ⊆ []

/-- Arbitrary types and constants in substitutions. Any number of input
atoms. No bound on the rest of the input or on the closed target. -/
theorem solve_iff (P : Problem) (h : Single P) : solve P = true ↔ Solvable P := by
  refine ⟨sound P,?_⟩
  cases P with
  | mk Γ a lhs rhs =>
    obtain ⟨⟨T,e,o⟩,k,p,q⟩ := h
    change Γ = [T] at e
    subst Γ
    exact complete lhs rhs o k p q

theorem open_iff (P : Problem) (h : Single P) :
    solve P = true ↔ OpenSolvable P := (solve_iff P h).trans (Matching.open_iff P).symm

/-- In particular one may impose the literal count and exact order. -/
theorem both_counts (lhs : Tm [T] a) (rhs : Tm [] a)
    (o : T.order = 6) (_literal : count (code lhs) = 1) (once : count (nf lhs) = 1)
    (p : symbols lhs ⊆ []) (q : symbols rhs ⊆ []) :
    solve ⟨[T],a,lhs,rhs⟩ = true ↔ Solvable ⟨[T],a,lhs,rhs⟩ :=
  solve_iff _ ⟨⟨T,rfl,Nat.le_of_eq o⟩,once,p,q⟩

end Matching.OnceSix
