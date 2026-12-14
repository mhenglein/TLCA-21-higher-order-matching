import CallObstruction

/-! In the one-slot frame of a first-order target, each successful
atomic reply on an admissible query can be repeated by a closed term
ignoring all arguments. No restriction on the order of unknowns. -/
namespace Matching.CallDemand

open Rows

variable {Γ : Ctx} {F : Frame} {K : Sig} {a b : Ty} {P : Problem} {d : Nat} {h : 2 ≤ d}

structure Plain (F : Frame) : Prop where
  one : F.limit = 1
  vars : ∀ n, Code.var n ∉ F.pool
  lams : ∀ w, Code.lam w ∉ F.pool
  parts : ∀ a f x, Code.app a f x ∈ F.pool → f ∈ F.pool ∧ x ∈ F.pool

theorem subparts {x t : Code} (p : x ∈ t.parts) :
    x.parts ⊆ t.parts ∧ x.binders ≤ t.binders := by
  induction t with
  | var | con =>
    simp only [Code.parts,List.mem_singleton] at p
    exact p ▸ ⟨List.Subset.refl _,Nat.le_refl _⟩
  | lam t ih =>
    rw [Code.parts,List.mem_cons] at p
    rcases p with rfl | q
    · exact ⟨List.Subset.refl _,Nat.le_refl _⟩
    · obtain ⟨s,h⟩ := ih q
      exact ⟨fun _ m => List.mem_cons_of_mem _ (s m),Nat.le_succ_of_le h⟩
  | app u f t ihf iht =>
    rw [Code.parts,List.mem_cons,List.mem_append] at p
    rcases p with rfl | q | q
    · exact ⟨List.Subset.refl _,Nat.le_refl _⟩
    · obtain ⟨s,h⟩ := ihf q
      exact ⟨fun _ m => List.mem_cons_of_mem _ (List.mem_append_left _ (s m)),
        Nat.le_trans h (Nat.le_max_left _ _)⟩
    · obtain ⟨s,h⟩ := iht q
      exact ⟨fun _ m => List.mem_cons_of_mem _ (List.mem_append_right _ (s m)),
        Nat.le_trans h (Nat.le_max_right _ _)⟩

theorem plain_target (t : Tm [] a) (l : (nf t).binders = 0)
    (v : ∀ n, Code.var n ∉ (nf t).parts) : Plain (frame t) := by
  refine ⟨by simp [frame,l],v,?_,?_⟩
  · intro w m
    have q := (subparts (t := nf t) m).2
    simp [Code.binders,l] at q
  · intro u f x m
    have q := (subparts (t := nf t) m).1
    apply And.intro
    · exact q (List.mem_cons_of_mem _ (List.mem_append_left _ f.held))
    · exact q (List.mem_cons_of_mem _ (List.mem_append_right _ x.held))

def Short (F : Frame) (K : Sig) (a : Ty) (v : F.Value a) :=
  ∃ s, v = (F.view a).up s ∧ ∀ c, s 0 = some c → c ∈ F.pool →
    ∃ t : Tm [] a, Uses K t ∧ ∃ r, F.denote t = (F.view a).up r ∧ r 0 = some c

def Printed (F : Frame) (K : Sig) (a : Ty) (v : F.Value a) :=
  ∀ c, (F.view a).down v 0 = some c → c ∈ F.pool →
    ∃ t : Tm [] a, Uses K t ∧ (F.view a).down (F.denote t) 0 = some c

theorem apply_short {f : F.Value (a ⇒ b)} {x : F.Value a}
    (pl : Plain F) (pf : Short F K (a ⇒ b) f) (px : Printed F K a x) :
    Short F K b (f x) := by
  obtain ⟨s,rfl,g⟩ := pf
  refine ⟨fun n => Frame.combine a (s n) ((F.view a).down x n),rfl,?_⟩
  intro c e m
  change Frame.combine a (s 0) ((F.view a).down x 0) = some c at e
  cases q : s 0 with
  | none => rw [q] at e; contradiction
  | some u =>
    cases r : (F.view a).down x 0 with
    | none => rw [q,r] at e; contradiction
    | some w =>
      rw [q,r] at e
      cases e
      have closed := pl.parts a u w m
      obtain ⟨t,ht,y,et,ey⟩ := g _ q closed.1
      obtain ⟨v,hv,ev⟩ := px _ r closed.2
      refine ⟨.app t v,And.intro ht hv,
        fun n => Frame.combine a (y n) ((F.view a).down (F.denote v) n),?_,?_⟩
      · change F.denote t (F.denote v) = _
        rw [et]
        rfl
      · change Frame.combine a (y 0) ((F.view a).down (F.denote v) 0) = _
        rw [ey,ev]; rfl

theorem print_atom {i : Nat} {v : F.Value (.atom i)} (p : Short F K (.atom i) v) :
    Printed F K (.atom i) v := by
  obtain ⟨s,rfl,g⟩ := p
  intro c e m
  obtain ⟨l,q,_⟩ := (F.clipped s 0 c).mp e
  obtain ⟨t,u,r,eq,er⟩ := g _ q m
  exact ⟨t,u,by rw [eq]; exact (F.clipped _ _ _).mpr ⟨l,er,m⟩⟩

theorem prints {w : World F.Base d} {v : Fin w.n → F.Value a} {q : Bool}
    (pl : Plain F) (p : Der K F.interp d w a v q)
    (i : Fin w.n) (g : ∀ {b} {x : Fin w.n → F.Value b}, w.given b x → Short F K b (x i)) :
    (if q then Printed F K else Short F K) a (v i) := by
  induction p with
  | var e => exact g e
  | @con w a j e =>
    refine ⟨fun _ => some (.con j),rfl,?_⟩
    intro c z _
    exact ⟨.con j,e,fun _ => some (.con j),rfl,z⟩
  | app _ _ ihf ihx => exact apply_short pl (ihf i g) (ihx i g)
  | base _ ih => exact print_atom (ih i g)
  | @lam w a b f _ _ =>
    intro c e m
    simp only [Frame.view,Option.map_eq_some_iff] at e
    obtain ⟨r,_,rfl⟩ := e
    exact (pl.lams r m).elim


theorem repeat_reply (pl : Plain F) {v : F.Value a} (hv : Inside F K h a v)
    {q : Query F a} (g : Valid F K h a q) {c : Code} (e : ask F a v q = some c) :
    ∃ t : Tm [] a, Uses K t ∧ ∀ r, Valid F K h a r → ask F a (F.denote t) r = some c := by
  induction a with
  | atom i =>
    have zero : ∀ r, Valid F K h (.atom i) r → @Eq Nat r 0 := by
      intro r hr
      change Nat.lt r F.limit at hr
      rw [pl.one] at hr
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
    have p : Printed F K (.atom i) v := by
      apply prints pl hv (0 : Fin 1)
      intro b x hx
      obtain ⟨n,rfl⟩ := hx
      refine ⟨fun _ => some (.var n),rfl,?_⟩
      intro w eq m
      cases eq
      exact (pl.vars n m).elim
    have z := zero q g
    subst q
    have m : c ∈ F.pool := by
      change F.read v 0 = _ at e
      unfold Frame.read at e
      split at e
      · obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp e
        exact y.property
      · contradiction
    obtain ⟨t,ht,et⟩ := p c e m
    exact ⟨t,ht,fun r h => by rw [zero r h]; exact et⟩
  | arr a b _ ih =>
    obtain ⟨t,u,w⟩ := ih (inside_app hv g.1) g.2 e
    let f : Tm [] (a ⇒ b) := .lam (ren shift t)
    refine ⟨f,Samples.rename_uses t u shift,?_⟩
    intro r hr
    have eq : F.denote f r.1 = F.denote t := by
      change eval F.interp (extend r.1 F.env) (ren shift t) = _
      rw [eval_ren]
      rfl
    change ask F b (F.denote f r.1) r.2 = _
    rw [eq]
    exact w r.2 hr.2

theorem allowed_spare (K : Sig) (Γ : Ctx) (a : Ty) : Uses K (spare Γ a) := by
  induction a generalizing Γ with
  | atom i => exact Or.inr ⟨i,rfl,rfl⟩
  | arr a _ _ ih => exact ih (a :: Γ)

def Reply (P : Problem) (h : 2 ≤ d) (e : Tuple P) (D : Needs (frame P.rhs) P.unknowns)
    (i : Var P.unknowns a) (c : Code) :=
  ∃ q, D i q ∧ Valid (frame P.rhs) P.alphabet h a q ∧
    ask (frame P.rhs) a (e i) q = some c

/-- Any unnamed component of a maximal tuple must be asked for
two different successful codes on every trace, including traces
at arbitrarily large comparison budgets. -/
theorem two_replies (pl : Plain (frame P.rhs)) {e : Tuple P} (fix : Fixed P e)
    {D : Needs (frame P.rhs) P.unknowns} (tr : Plan P h e D) (i : Var P.unknowns a)
    (n : ¬ Named (frame P.rhs) P.alphabet a (e i)) :
    ∃ c w, c ≠ w ∧ Reply P h e D i c ∧ Reply P h e D i w := by
  classical
  by_cases p : ∃ c, Reply P h e D i c
  · obtain ⟨c,m⟩ := p
    obtain ⟨q,sel,hq,eq⟩ := m
    obtain ⟨t,u,g⟩ := repeat_reply pl (inside_of_universal fix.1.2 h i) hq eq
    apply Classical.byContradiction
    intro no
    apply n
    apply locked fix tr i (v := (frame P.rhs).denote t) ⟨t,u,rfl⟩
    intro r test hr w ew
    have same : c = w := Classical.byContradiction fun ne =>
      no ⟨c,w,ne,⟨q,sel,hq,eq⟩,⟨r,test,hr,ew⟩⟩
    exact same ▸ g r hr
  · exfalso
    apply n
    apply locked fix tr i (v := (frame P.rhs).denote (spare [] a))
      ⟨_,allowed_spare _ _ _,rfl⟩
    intro r test hr w ew
    exact (p ⟨w,r,test,hr,ew⟩).elim

end Matching.CallDemand
