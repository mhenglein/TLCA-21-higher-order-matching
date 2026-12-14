import AdvSelectors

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
  rw [observe,read_proj,if_pos rfl,(delta_top L a).semantic rigid e,read_proj,read_proj]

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
  simp only [choice,L.different,L.zero_dot,L.zero_one,if_pos] at d y z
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
