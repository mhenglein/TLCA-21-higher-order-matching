import AdvRows

/-! # Early tests, witnesses and counterexamples -/

/-! What happens to the five tests of Dudenhefner, arXiv:2602.02091v2,
Lemma 3.21, when conversion includes eta. Only the parameters z₁ and p
are used. The positions of other symbols and the number of rules do not
matter. See README.md for the embedding into the full signature. -/
namespace Matching.Adversary.Bypass

variable {n i : Nat} {Γ : Ctx}

/-- Only the positions which the witness inspects need separation. -/
structure Letters (n : Nat) where
  zero : Fin n
  one : Fin n
  mark : Fin n
  dot : Fin n
  top : Fin n
  bot : Fin n
  different : one ≠ dot
  zero_dot : zero ≠ dot
  zero_one : zero ≠ one
  top_dot : top ≠ dot
  top_one : top ≠ one

abbrev Endo (i n : Nat) := K i n ⇒ K i n

def delta (L : Letters n) (a : Fin n) : Tm Γ (Endo i n) :=
  .lam (abstractN (n := n) (args (.var (weaken i n .vz))
    (fun j => .var (atSlot i n (if j = L.top then a else L.bot)))))

def choice (L : Letters n) (j : Fin n) : Fin n :=
  if j = L.dot then L.mark else if j = L.one then L.zero else L.one

def term (i : Nat) (L : Letters n) : Tm [] (K i n ⇒ Endo i n ⇒ K i n) :=
  .lam (.lam (abstractN (n := n) (args (.var (weaken i n (.vs .vz)))
    (fun j => if j = L.one then
      args (.app (.var (weaken i n .vz)) (proj i L.top))
        (fun k => .var (atSlot i n (choice L k)))
      else .var (atSlot i n j)))))

def use (L : Letters n) (z : Tm Γ (K i n)) (p : Tm Γ (Endo i n)) : Tm Γ (K i n) :=
  .app (.app (sub empty (term i L)) z) p

theorem delta_top (L : Letters n) (a : Fin n) :
    Conv (Γ := Γ) (.app (delta (i := i) L a) (proj i L.top)) (proj i a) := by
  apply by_eval
  intro e
  apply run_ext (i := i) (n := n)
  intro x
  simp only [delta,eval,eval_abstract,eval_args,old,extend,slot,read_proj,ite_true]

theorem observe (L : Letters n) (z : Tm Γ (K i n)) (p : Tm Γ (Endo i n))
    (e : Assignment Tree Γ) (x : Fin n → Spine) :
    run (i := i) (n := n) (eval rigid e (use L z p)) x =
    run (i := i) (n := n) (eval rigid e z)
      (fun j => if j = L.one then
        run (i := i) (n := n) (eval rigid e (.app p (proj i L.top))) (fun k => x (choice L k))
        else x j) := by
  simp only [use,term,eval,eval_sub,eval_abstract,eval_args,old,extend]
  congr 1
  funext j
  split <;> simp only [eval_args,eval,old,extend,slot]
  have h (Δ : Ctx) (v : Assignment Tree Δ) :
      eval rigid v (proj i L.top) = eval rigid e (proj i L.top) := by
    apply run_ext (i := i) (n := n)
    intro y
    rw [read_proj,read_proj]
  rw [h _ _]
  rfl

def ident (i n : Nat) : Tm Γ (Endo i n) := .lam (.var .vz)

theorem guard (L : Letters n) (u : Tm Γ (K i n)) :
    Conv (use L u (ident i n)) u := by
  apply by_eval
  intro e
  apply run_ext (i := i) (n := n)
  intro x
  rw [observe]
  congr 1
  funext j
  split
  · subst j
    change run (i := i) (n := n) (eval rigid e (proj i L.top)) _ = _
    rw [read_proj]
    simp [choice,L.top_dot,L.top_one]
  · rfl

theorem data_row (L : Letters n) (a : Fin n) :
    Conv (Γ := Γ) (use L (proj i L.one) (delta L a)) (proj i (choice L a)) := by
  apply by_eval
  intro e
  apply run_ext (i := i) (n := n)
  intro x
  rw [observe,read_proj,ite_eq_left rfl,(delta_top L a).semantic rigid e,read_proj,read_proj]

/-- In order, the five tests are F, H, G at dot, G at one and G at zero. -/
theorem five (L : Letters n) (u : Tm Γ (K i n)) :
    Conv (use L u (ident i n)) u ∧
    Conv (Γ := Γ) (use L (proj i L.one) (delta L L.dot)) (proj i L.mark) ∧
    Conv (Γ := Γ) (use L (proj i L.one) (delta L L.dot)) (proj i L.mark) ∧
    Conv (Γ := Γ) (use L (proj i L.one) (delta L L.one)) (proj i L.zero) ∧
    Conv (Γ := Γ) (use L (proj i L.one) (delta L L.zero)) (proj i L.one) := by
  have d := data_row (Γ := Γ) (i := i) L L.dot
  have y := data_row (Γ := Γ) (i := i) L L.one
  have z := data_row (Γ := Γ) (i := i) L L.zero
  simp only [choice,L.different,L.zero_dot,L.zero_one,ite_eq_left] at d y z
  exact ⟨guard L u,d,d,y,z⟩

abbrev Rule (i n : Nat) := Endo i n ⇒ Endo i n
abbrev Star (i n : Nat) := Endo i n ⇒ (Endo i n ⇒ K i n) ⇒ K i n
abbrev Tail (i n : Nat) := Rule i n ⇒ K i n ⇒ Star i n ⇒ Endo i n ⇒ K i n

def fullType (i n : Nat) : Nat → Ty
  | 0 => Tail i n
  | l+1 => Rule i n ⇒ fullType i n l

def witness (i : Nat) (L : Letters n) : (l : Nat) → Tm [] (fullType i n l)
  | 0 => .lam (.lam (.lam (.lam (use L (.var (.vs (.vs .vz))) (.var .vz)))))
  | l+1 => .lam (sub empty (witness i L l))

variable {l : Nat}

def supply : {l : Nat} → Tm Γ (fullType i n l) →
    (Fin l → Tm Γ (Rule i n)) → Tm Γ (Tail i n)
  | 0, t, _ => t
  | l+1, t, r => supply (l := l) (.app t (r 0)) (fun j => r j.succ)

def applyAll (L : Letters n) (r : Fin l → Tm Γ (Rule i n)) (z₀ : Tm Γ (Rule i n))
    (z₁ : Tm Γ (K i n)) (expand : Tm Γ (Star i n)) (p : Tm Γ (Endo i n)) :=
  Tm.app (.app (.app (.app (supply (sub empty (witness i L l)) r) z₀) z₁) expand) p

theorem no_rules (L : Letters n) (r : Fin l → Tm Γ (Rule i n))
    (t : Tm Γ (fullType i n l)) (e : Assignment Tree Γ)
    (h : eval rigid e t = eval rigid reflectVars (witness i L l)) :
    eval rigid e (supply t r) = eval rigid reflectVars (witness i L 0) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    apply ih (fun j => r j.succ) (.app t (r 0))
    refine (congrArg (fun f : Obj (fullType i n (l+1)) => f (eval rigid e (r 0))) h).trans ?_
    simp only [witness,eval,eval_sub]
    congr 1
    funext _ x
    cases x

theorem erased (L : Letters n) (r : Fin l → Tm Γ (Rule i n)) (z₀ : Tm Γ (Rule i n))
    (z₁ : Tm Γ (K i n)) (expand : Tm Γ (Star i n)) (p : Tm Γ (Endo i n)) :
    Conv (applyAll L r z₀ z₁ expand p) (use L z₁ p) := by
  apply by_eval
  intro e
  have c {a : Ty} {Δ : Ctx} (f : Assignment Tree Δ) (v : Tm [] a) :
      eval rigid f (sub empty v) = eval rigid reflectVars v := by
    rw [eval_sub]
    congr 1
    funext _ x
    cases x
  unfold applyAll
  rw [eval,eval,eval,eval,no_rules L r _ e (c e _)]
  simp only [witness,use,eval,extend,c]

/-- The same closed witness works at the full type, including every rule
argument. No hypotheses on the rule, initialisation or expansion terms. -/
theorem all_inputs (L : Letters n) (r : Fin l → Tm Γ (Rule i n)) (z₀ : Tm Γ (Rule i n))
    (expand : Tm Γ (Star i n)) (u : Tm Γ (K i n)) :
    Conv (applyAll L r z₀ u expand (ident i n)) u ∧
    Conv (applyAll L r z₀ (proj i L.one) expand (delta L L.dot)) (proj i L.mark) ∧
    Conv (applyAll L r z₀ (proj i L.one) expand (delta L L.one)) (proj i L.zero) ∧
    Conv (applyAll L r z₀ (proj i L.one) expand (delta L L.zero)) (proj i L.one) := by
  obtain ⟨a,b,_,c,d⟩ := five L u
  exact ⟨(erased L r z₀ _ expand _).trans a,(erased L r z₀ _ expand _).trans b,
    (erased L r z₀ _ expand _).trans c,(erased L r z₀ _ expand _).trans d⟩

end Matching.Adversary.Bypass

/-! Pack the five tests into the single equation of Theorem 3.22.
The rule, initialisation and expansion tuples are independent. -/
namespace Matching.Adversary.Equation

open Bypass

variable {i l n : Nat} {Γ Δ : Ctx} {a : Ty}

structure Supply (i n l : Nat) where
  rules : Fin l → Tm [] (Rule i n)
  init : Tm [] (Rule i n)
  expand : Tm [] (Star i n)

def call (r : Supply i n l) (x : Tm Γ (fullType i n l))
    (z : Tm Γ (K i n)) (p : Tm Γ (Endo i n)) : Tm Γ (K i n) :=
  .app (.app (.app (.app (supply x (fun j => sub empty (r.rules j)))
    (sub empty r.init)) z) (sub empty r.expand)) p

abbrev Y (i n : Nat) :=
  Endo i n ⇒ K i n ⇒ K i n ⇒ K i n ⇒ K i n ⇒ O i

def leftSide (L : Letters n) (f h g : Supply i n l) :
    Tm [fullType i n l] (Y i n ⇒ O i) :=
  .lam (.app (.app (.app (.app (.app (.var .vz)
    (.lam (call f (.var (.vs (.vs .vz))) (.var .vz) (Bypass.ident i n))))
    (call h (.var (.vs .vz)) (proj i L.one) (delta L L.dot)))
    (call g (.var (.vs .vz)) (proj i L.one) (delta L L.dot)))
    (call g (.var (.vs .vz)) (proj i L.one) (delta L L.one)))
    (call g (.var (.vs .vz)) (proj i L.one) (delta L L.zero)))

def rightSide (i : Nat) (L : Letters n) : Tm [] (Y i n ⇒ O i) :=
  .lam (.app (.app (.app (.app (.app (.var .vz) (Bypass.ident i n))
    (proj i L.mark)) (proj i L.mark)) (proj i L.zero)) (proj i L.one))

def equation (L : Letters n) (f h g : Supply i n l) : Problem :=
  ⟨[fullType i n l],Y i n ⇒ O i,leftSide L f h g,rightSide i L⟩

theorem supply_sub (σ : Sub Γ Δ) (x : Tm Γ (fullType i n l))
    (r : Fin l → Tm Γ (Rule i n)) :
    sub σ (supply x r) = supply (sub σ x) (fun j => sub σ (r j)) := by
  induction l with
  | zero => rfl
  | succ l ih => exact ih (.app x (r 0)) (fun j => r j.succ)

theorem call_sub (L : Letters n) (r : Supply i n l) (σ : Sub Γ Δ)
    (x : Tm Γ (fullType i n l))
    (e : sub σ x = sub empty (witness i L l))
    (z : Tm Γ (K i n)) (p : Tm Γ (Endo i n)) :
    Conv (sub σ (call r x z p)) (use L (sub σ z) (sub σ p)) := by
  simp only [call,sub,supply_sub,e]
  exact erased L _ _ _ _ _

theorem round (L : Letters n) (r : Supply i n l) (σ : Sub Γ Δ)
    (x : Tm Γ (fullType i n l))
    (e : sub σ x = sub empty (witness i L l)) (j : Fin n) :
    Conv (sub σ (call r x (proj i L.one) (delta L j))) (proj i (choice L j)) := by
  refine (call_sub L r σ x e _ _).trans ?_
  refine Conv.trans ?_ ((Conv.subst σ (data_row L j)).trans (sub_proj _ _))
  unfold use
  rw [sub,sub,sub_sub,empty_unique (fun x => sub σ (empty x)) empty]
  exact .refl _

theorem shift_closed (v : Tm [] a) :
    ren (shift (Γ := Γ) (a := b)) (sub empty v) = sub empty v := by
  rw [ren_sub,empty_unique (fun x => ren shift (empty x)) empty]

theorem all_systems (L : Letters n) (f h g : Supply i n l) :
    Solvable (equation L f h g) := by
  let σ : Sub [fullType i n l] [] := push (witness i L l) empty
  let τ := @slift _ _ (Y i n) σ
  have e : sub τ (.var (.vs .vz)) = sub empty (witness i L l) := by
    change ren shift (witness i L l) = _
    conv => lhs; arg 2; rw [← sub_id (witness i L l)]
    rw [empty_unique vars empty,shift_closed]
  have v : sub (slift (b := K i n) τ) (.var (.vs (.vs .vz))) = sub empty (witness i L l) := by
    change ren shift (sub τ (.var (.vs .vz))) = _
    rw [e,shift_closed]
  have p := round L h τ _ e L.dot
  have q := round L g τ _ e L.dot
  have r := round L g τ _ e L.one
  have s := round L g τ _ e L.zero
  simp only [choice,L.different,L.zero_dot,L.zero_one,ite_eq_left] at p q r s
  refine ⟨σ,.lam (.app (.app (.app (.app (.app (.refl _) (.lam ?_)) p) q) r) s)⟩
  exact (call_sub L f _ _ v _ _).trans (guard L _)

end Matching.Adversary.Equation

/-! Eliminate all guards on one designated selector slot. Each guard
gets its own inaccessible rigid head. The remaining parameters have
arbitrary types and can vary from one row to the next. -/
namespace Matching.Adversary

variable {Γ Δ Θ : Ctx} {a b : Ty} {i n : Nat}

structure Guard (Γ : Ctx) (i n : Nat) where
  {ctx : Ctx}
  rest : Sub Γ ctx
  children : Fin n → Tm ctx (O i)

def Guard.original (g : Guard Γ i n) : Row (K i n :: Γ) i :=
  ⟨slift g.rest, args (.var .vz) (fun j => ren shift (g.children j))⟩

def Guard.pick (g : Guard Γ i n) (j : Fin n) : Row (K i n :: Γ) i :=
  ⟨push (proj i j) g.rest, g.children j⟩

def Guard.stop (g : Guard Γ i n) : Row (K i n :: Γ) i :=
  ⟨push (ignore n (.var .vz)) (fun x => ren shift (g.rest x)), .var .vz⟩

def Guard.tests (g : Guard Γ i n) : List (Row (K i n :: Γ) i) :=
  g.stop :: (List.finRange n).map g.pick

theorem specialize (g : Guard Γ i n) {t : Body Γ i n} (h : g.original.pass t)
    (z : Tm Θ (K i n)) (ρ : Sub g.ctx Θ) :
    Conv (sub (push z (fun x => sub ρ (g.rest x))) t)
      (args z (fun j => sub ρ (g.children j))) := by
  have q := Conv.subst (push z ρ) h
  unfold Guard.original at q
  dsimp only at q
  rw [sub_sub,args_sub] at q
  have eq : (fun {a} (x : Var (K i n :: Γ) a) =>
      sub (push z ρ) (slift g.rest x)) = @push _ _ _ z (fun x => sub ρ (g.rest x)) := by
    funext _ x
    cases x with
    | vz => rfl
    | vs x => rw [slift,sub_ren]; rfl
  rw [eq] at q
  simp only [sub_ren,sub,push,shift] at q
  exact q

theorem to_tests (g : Guard Γ i n) {t : Body Γ i n} (h : g.original.pass t) :
    ∀ q ∈ g.tests, q.pass t := by
  intro q m
  rcases List.mem_cons.mp m with rfl | m
  · have p := specialize g h (ignore n (.var .vz : Tm (O i :: g.ctx) (O i)))
      (Live.asSub shift)
    simp only [Live.as_ren] at p
    exact p.trans (ignore_args _ _)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    have p := specialize g h (proj i j) vars
    simp only [sub_id] at p
    exact p.trans (proj_args j _)

theorem under_put (σ : Sub (a :: Γ) Δ) (z : Tm (a :: Γ) a) (t : Tm (a :: Γ) b) :
    sub σ (sub (put z) t) = sub (push (sub σ z) (fun x => σ (.vs x))) t := by
  rw [sub_sub]
  congr 1
  funext _ x
  cases x <;> rfl

theorem sub_ignore (n : Nat) (s : Tm Γ (O i)) (σ : Sub Γ Δ) :
    Conv (sub σ (ignore n s)) (ignore n (sub σ s)) := by
  apply by_eval
  intro e
  rw [eval_sub]
  apply run_ext (i := i) (n := n)
  intro x
  rw [read_ignore,read_ignore,eval_sub]

theorem use_copy (g : Guard Γ i n) (t : Body Γ i n)
    (p : ∀ j, (g.pick j).pass t) : g.original.pass (copy t) := by
  unfold Row.pass Guard.original copy
  dsimp only
  rw [args_sub]
  apply args_congr (.refl _)
  intro j
  rw [under_put]
  refine Conv.trans ?_ (Conv.rename shift (p j))
  unfold Guard.pick
  dsimp only
  rw [ren_sub]
  apply sub_congr
  intro _ x
  cases x with
  | vz =>
    exact (sub_proj _ _).trans ((show Conv (ren shift (proj i j)) (proj i j) by
      rw [← Live.as_ren]
      exact sub_proj _ _).symm)
  | vs x => exact .refl _

theorem use_stop (g : Guard Γ i n) (t : Body Γ i n) (p : g.stop.pass t)
    (s : Tm (K i n :: g.ctx) (O i)) :
    Conv (sub (push (ignore n s) (fun x => ren shift (g.rest x))) t) s := by
  have h := Conv.subst (push s (Live.asSub shift)) p
  unfold Guard.stop at h
  dsimp only at h
  rw [sub_sub,sub,push] at h
  refine Conv.trans ?_ h
  apply sub_congr
  intro _ x
  cases x with
  | vz =>
    exact (sub_ignore n (.var .vz : Tm (O i :: g.ctx) (O i)) (push s (Live.asSub shift))).symm
  | vs x =>
    simp only [push,sub_ren,shift]
    exact (show Conv (sub (Live.asSub shift) (g.rest x)) (ren shift (g.rest x)) from
      by rw [Live.as_ren]; exact .refl _).symm

theorem of_tests (g : Guard Γ i n) (t : Body Γ i n) (h : ∀ q ∈ g.tests, q.pass t) :
    g.original.pass (rebuild t) := by
  have u := use_copy g t fun j => h _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
  have w := use_stop g t (h _ List.mem_cons_self) (sub g.original.give (copy t))
  unfold Row.pass rebuild
  rw [under_put]
  refine Conv.trans ?_ (w.trans u)
  apply sub_congr
  intro _ x
  cases x with
  | vz => exact sub_ignore _ _ _
  | vs x => exact .refl _

def original (gs : List (Guard Γ i n)) (qs : List (Row (K i n :: Γ) i)) :=
  gs.map Guard.original ++ qs

def reduced (gs : List (Guard Γ i n)) (qs : List (Row (K i n :: Γ) i)) :=
  gs.flatMap Guard.tests ++ qs

theorem guards_iff (gs : List (Guard Γ i n)) (qs : List (Row (K i n :: Γ) i))
    (l : leafRows qs = true) :
    HasBody (original gs qs) ↔ HasBody (reduced gs qs) := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t,?_⟩
    intro q m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨g,a,b⟩ := List.mem_flatMap.mp m
      exact to_tests g (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨g,a,rfl⟩))) q b
    · exact h _ (List.mem_append_right _ m)
  · rintro ⟨t,h⟩
    refine ⟨rebuild t,?_⟩
    intro q m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨g,a,rfl⟩ := List.mem_map.mp m
      exact of_tests g t fun q b => h q (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,a,b⟩))
    · exact leaf_pass t q (List.all_eq_true.mp l q m) (h _ (List.mem_append_right _ m))

def solve (gs : List (Guard Γ i n)) (qs : List (Row (K i n :: Γ) i)) :=
  decideLeaves (reduced gs qs)

theorem solve_iff (gs : List (Guard Γ i n)) (qs : List (Row (K i n :: Γ) i))
    (h : leafRows (reduced gs qs) = true) :
    solve gs qs = true ↔ Solvable (problem (original gs qs)) := by
  have l : leafRows qs = true :=
    List.all_eq_true.mpr fun q m => List.all_eq_true.mp h q (List.mem_append_right _ m)
  exact (leaves_iff _ h).trans ((guards_iff gs qs l).symm.trans (packed _).symm)

end Matching.Adversary

/-! Controls for the reconstruction and the scope of the counterexample. -/
namespace Matching.Adversary.Examples

abbrev o := O 0
abbrev U := K 0 1
abbrev B := K 0 2

def a : Tm Γ o := .con 2
def b : Tm Γ o := .con 3
def F : Tm Γ U := .con 4

def six : Bypass.Letters 6 :=
  ⟨0,1,2,3,4,5,by decide,by decide,by decide,by decide,by decide⟩

theorem six_guard (u : Tm Γ (K 0 6)) :
    Conv (Bypass.use six u (Bypass.ident 0 6)) u :=
  Bypass.guard six u

def unary : Guard [] 0 1 := ⟨(empty : Sub [] []),fun _ => a⟩
def wrong : Row [U] 0 := ⟨(push F empty : Sub [U] []),a⟩

/-- Substitution of the rigid F for u forces F a, not a. -/
theorem need_stop : ¬ HasBody (original [unary] [wrong]) := by
  rintro ⟨t,h⟩
  have p := specialize unary (h _ List.mem_cons_self) (F : Tm [] U) empty
  have q : wrong.pass t := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have e : Conv (Γ := []) (.app F a) a := by
    refine p.symm.trans (Conv.trans ?_ q)
    apply sub_congr
    intro _ x
    cases x with
    | vz => exact .refl _
    | vs x => cases x
  have c := e.same_nf
  cases c

theorem omitted : HasBody [unary.pick 0,wrong] := by
  refine ⟨a,?_⟩
  intro r m
  simp at m
  rcases m with rfl|rfl <;> exact .refl _

theorem negative : solve [unary] [wrong] = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact need_stop ((packed _).mp ((solve_iff [unary] [wrong] rfl).mp h))

def eitherHead : Guard [B] 0 1 :=
  ⟨(push (proj 0 0) empty : Sub [B] []),fun _ => a⟩

def skip : Row [U,B] 0 :=
  ⟨(push F (push (proj 0 1) empty) : Sub [U,B] []),b⟩

def branch : Body [B] 0 1 :=
  .app (.app (.var (.vs .vz)) (.app (.var .vz) a)) b

theorem positive : solve [eitherHead] [skip] = true := by
  apply (solve_iff [eitherHead] [skip] rfl).mpr
  apply (packed _).mpr
  refine ⟨branch,?_⟩
  intro r m
  simp [original] at m
  rcases m with rfl|rfl <;> exact conv_iff.mpr rfl

/-- The outer copy is needed when the ordinary input is a constructor. -/
theorem outer : skip.pass branch ∧ ¬ skip.pass (copy branch) ∧ skip.pass (rebuild branch) := by
  have h : skip.pass branch := conv_iff.mpr rfl
  refine ⟨h,?_,leaf_pass branch skip rfl h⟩
  intro p
  have e := p.same_nf
  cases e

def twice : Body [] 0 1 := .app (.var .vz) (.app (.var .vz) a)

/-- Seeing the projection and stop cannot count a repeated visit. -/
theorem multiplicity :
    (∀ r ∈ unary.tests, r.pass twice) ∧ ¬ unary.original.pass twice := by
  constructor
  · intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact conv_iff.mpr rfl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    have : j = 0 := Subsingleton.elim _ _
    subst j
    exact conv_iff.mpr rfl
  · intro h
    have e := h.same_nf
    cases e

end Matching.Adversary.Examples

/-! A false positive when one slot accepts a function as an argument.
The challenge and all probes are in the same beta-eta matching problem
language. Quantify over arbitrary cases for the fresh ground name. -/
namespace Matching.Adversary.Reentry

abbrev o := O 0
abbrev H := o ⇒ (o ⇒ o) ⇒ o

def a : Tm Γ o := .con 2
def b : Tm Γ o := .con 3
def ident : Tm Γ (o ⇒ o) := .lam (.var .vz)

def pair (z : Tm Γ H) (x : Tm Γ o) (k : Tm Γ (o ⇒ o)) : Tm Γ o :=
  .app (.app z x) k

def first : Tm Γ H := .lam (.lam (.var (.vs .vz)))
def second (y : Tm Γ o) : Tm Γ H := .lam (.lam
  (.app (.var .vz) (ren shift (ren shift y))))
def stop (y : Tm Γ o) : Tm Γ H := .lam (.lam (ren shift (ren shift y)))

/-- D x k = k x. This input feeds an argument to its sibling. -/
def D : Tm [] H := .lam (.lam (.app (.var .vz) (.var (.vs .vz))))

def ask (z : Tm Γ H) (t : Tm Γ o) : Row [H] 0 := ⟨push z empty,t⟩
def challenge : Row [H] 0 :=
  ⟨vars,pair (.var .vz) a ident⟩
def ordinary := ask D b

def tests : List (Row [H] 0) :=
  [ask (first : Tm [] H) a,ask (second (.var .vz : Tm [o] o)) (.var .vz),
    ask (stop (.var .vz : Tm [o] o)) (.var .vz),ordinary]

/-- S z = z a (fun _ => z b id). -/
def S : Tm [H] o :=
  pair (.var .vz) a (.lam (pair (.var (.vs .vz)) b ident))

theorem probes (y : Tm Γ o) :
    (ask (first : Tm Γ H) a).pass S ∧
    (ask (second y) y).pass S ∧ (ask (stop y) y).pass S := by
  refine ⟨conv_iff.mpr rfl,?_,?_⟩
  · apply by_eval
    intro e
    simp only [S,ask,second,pair,sub,slift,push,ren,shift,eval,eval_ren,extend,ident]
    rfl
  · apply by_eval
    intro e
    simp only [S,ask,stop,pair,sub,slift,push,ren,shift,eval,eval_ren,extend]
    rfl

theorem yes : HasBody tests := by
  refine ⟨S,?_⟩
  intro q m
  simp [tests] at m
  rcases m with rfl|rfl|rfl|rfl <;> exact conv_iff.mpr rfl

theorem no : ¬ HasBody [challenge,ordinary] := by
  rintro ⟨t,h⟩
  have q : challenge.pass t := h _ List.mem_cons_self
  change Conv (sub vars t) (pair (.var .vz) a ident) at q
  rw [sub_id] at q
  have y := q.subst ordinary.give
  have v := y.symm.trans (h ordinary (List.mem_cons_of_mem _ List.mem_cons_self))
  have c := v.same_nf
  cases c

theorem false_positive :
    Solvable (problem tests) ∧ ¬ Solvable (problem [challenge,ordinary]) :=
  ⟨(packed _).mpr yes,fun h => no ((packed _).mp h)⟩

end Matching.Adversary.Reentry

/-! Dudenhefner, Example 2.20. The two rules 00 -> 10 and 01 -> 11
are a single schema on the Boolean alphabet. -/
namespace Matching.Adversary.Source

open Equation _root_.Matching.Adversary.Examples

inductive Steps : List Bool → List Bool → Prop
  | refl (w) : Steps w w
  | add {u} (pre post : List Bool) (letter : Bool) :
      Steps u (pre ++ (false :: letter :: post)) →
      Steps u (pre ++ (true :: letter :: post))

theorem invariant {u v} (h : Steps u v) : u.getLast? = v.getLast? := by
  induction h with
  | refl => rfl
  | add pre post c _ ih =>
    refine ih.trans ?_
    simp [List.getLast?_append]

theorem last (x : Bool) (n : Nat) : (List.replicate (n+1) x).getLast? = some x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

def reaches := ∃ n, Steps (List.replicate (n+1) false) (List.replicate (n+1) true)

theorem negative_source : ¬ reaches := by
  rintro ⟨n,h⟩
  have v := invariant h
  rw [last,last] at v
  cases v

/-- Example 2.20 fails on the source side. Its translated βη equation
succeeds regardless of the contents of the three ignored tuples. -/
theorem mismatch (f h g : Supply 0 6 2) :
    ¬ reaches ∧ Solvable (equation six f h g) :=
  ⟨negative_source,all_systems six f h g⟩

end Matching.Adversary.Source
