import AdvMarkerQueue

/-! # Restrictions on the marked and single-call equations

The observation ends at atom j. The only permitted atoms are 0 and j.
Taking j = 0 therefore checks the one-atom case directly. -/

namespace Matching.Adversary.Marker

open Trim (C o U)
open Arena Arena.Paths Arena.Code
open Fragment (All result)
variable {Γ Δ : Ctx} {T a b : Ty} {j n m : Nat}

def UsesOnly (j : Nat) : Ty → Prop
  | .atom i => i = 0 ∨ i = j
  | .arr a b => UsesOnly j a ∧ UsesOnly j b

def Bound (j n : Nat) (a : Ty) := UsesOnly j a ∧ a.order ≤ n

theorem include_pure (h : Pure a) : UsesOnly j a := by
  induction a with
  | atom => exact Or.inl h
  | arr _ _ p q => exact ⟨p h.1,q h.2⟩

theorem one_atom (h : UsesOnly 0 a) : Pure a := by
  induction a with
  | atom => exact h.elim id id
  | arr _ _ p q => exact ⟨p h.1,q h.2⟩

theorem widen (h : Direct.Fits a) (d : 7 ≤ n) : Bound j n a :=
  ⟨include_pure h.1,Nat.le_trans h.2 d⟩

theorem apply_term {v : Tm Γ (a ⇒ b)} {x : Tm Γ a}
    (h : All (Bound j n) v) (k : All (Bound j n) x) : All (Bound j n) (.app v x) :=
  ⟨⟨(result h).1.2,Nat.le_trans (Nat.le_max_right _ _) (result h).2⟩,h,k⟩

theorem rename_term {t : Tm Γ a} (h : All (Bound j n) t) (ρ : Ren Γ Δ) :
    All (Bound j n) (ren ρ t) := Fragment.map h (fun p => p) ρ

theorem atom0 (d : 7 ≤ n) : Bound j n o := widen (Direct.wide Direct.small_o) d
theorem unary (d : 7 ≤ n) : Bound j n U := widen (Direct.wide Direct.small_U) d
theorem obs (d : 7 ≤ n) : Bound j n (o ⇒ O j) :=
  ⟨⟨Or.inl rfl,Or.inr rfl⟩,Nat.le_trans (by change 2 ≤ 7; decide) d⟩

theorem target_ok (j : Nat) (d : 7 ≤ n) : All (Bound j n) (target j) := by
  have z := atom0 (j := j) d
  have f := unary (j := j) d
  have g := obs (j := j) d
  have w : Bound j n (O j) := ⟨Or.inr rfl,Nat.le_trans (by change 1 ≤ 7; decide) d⟩
  have a : Bound j n ((o ⇒ O j) ⇒ O j) := ⟨⟨g.1,w.1⟩,Nat.le_trans (by change 3 ≤ 7; decide) d⟩
  have b : Bound j n (o ⇒ (o ⇒ O j) ⇒ O j) := ⟨⟨z.1,a.1⟩,Nat.le_trans (by change 3 ≤ 7; decide) d⟩
  exact ⟨⟨⟨f.1,b.1⟩,Nat.le_trans (by change 3 ≤ 7; decide) d⟩,b,a,w,g,z,f,z,f,z⟩

theorem show_ok (j : Nat) : All (Bound j 7) (showResult (Γ := Γ) j) := by
  have z := atom0 (j := j) (Nat.le_refl 7)
  have f := unary (j := j) (Nat.le_refl 7)
  have g := obs (j := j) (Nat.le_refl 7)
  have w : Bound j 7 (O j) := ⟨Or.inr rfl,by change 1 ≤ 7; decide⟩
  have c := widen (j := j) (Direct.wide Direct.small_C) (Nat.le_refl 7)
  have t := target_ok j (Nat.le_refl 7)
  exact ⟨⟨⟨c.1,t.1.1⟩,by change 4 ≤ 7; decide⟩,t.1,t.2.1,t.2.2.1,w,g,z,⟨f,c,f⟩,z⟩

theorem rows_ok (M : Queue.Machine m) : Direct.Every (rows M) :=
  (Direct.fixed_shape M).2.2.2.2.1

theorem ask_order (h : T.order = 7) : (Ask j T).order = 8 := by
  change max (T.order+1) 1 = 8
  rw [h]
  rfl

theorem subject_order (h : T.order = 7) : (Subject j T).order = 9 := by
  change max ((Ask j T).order+1) 1 = 9
  rw [ask_order h]
  rfl

theorem ask_bound (j : Nat) (t : Pure T) (h : T.order = 7) : Bound j 9 (Ask j T) :=
  ⟨⟨include_pure t, Or.inr rfl⟩,Nat.le_of_eq (ask_order h) |>.step⟩

theorem subject_bound (j : Nat) (t : Pure T) (h : T.order = 7) :
    Bound j 9 (Subject j T) :=
  ⟨⟨(ask_bound j t h).1,Or.inr rfl⟩,Nat.le_of_eq (subject_order h)⟩


theorem once_ok (j : Nat) {p : Tm [T] C} (k : Direct.Every p) (t : Pure T)
    (h : T.order = 7) : All (Bound j 9) (once j p).lhs := by
  have z := atom0 (j := j) (by decide : 7 ≤ 9)
  have f := unary (j := j) (by decide : 7 ≤ 9)
  have g := obs (j := j) (by decide : 7 ≤ 9)
  have w : Bound j 9 (O j) := ⟨Or.inr rfl,by change 1 ≤ 9; decide⟩
  have a : Bound j 9 T := ⟨include_pure t,Nat.le_trans (Nat.le_of_eq h) (by decide)⟩
  have q : All (Bound j 9) (focus p) := by
    have u : Bound j 9 (T ⇒ o) :=
      ⟨⟨a.1,z.1⟩,Nat.le.step (Nat.le_of_eq (ask_order (j := 0) h))⟩
    exact ⟨u,z,⟨f,Fragment.map k (fun v => widen v (by decide)) _,f⟩,z⟩
  have b : All (Bound j 9) (probe j (focus p)) :=
    ⟨ask_bound j t h,w,g,z,rename_term (rename_term q _) _,a⟩
  have r := target_ok j (by decide : 7 ≤ 9)
  exact ⟨r.1,r.2.1,r.2.2.1,w,subject_bound j t h,rename_term b _⟩

theorem choose_ok (j : Nat) {x : Tm [] T} (k : Direct.Every x) (t : Pure T)
    (h : T.order = 7) : All (Bound j 9) (choose j x) := by
  have w : Bound j 9 (O j) := ⟨Or.inr rfl,by change 1 ≤ 9; decide⟩
  refine ⟨subject_bound j t h,w,ask_bound j t h,?_⟩
  have eq := sub_ren x (void (Γ := [Ask j T])) vars
  rw [sub_id,empty_unique (fun i => vars (void (Γ := [Ask j T]) i)) empty] at eq
  rw [← eq]
  exact Fragment.map k (fun v => widen v (by decide)) _

/-- Every subterm, even inside a redex, obeys the signature and order
restriction. The target and the type of the answer are fixed. -/
def Restricted (j n : Nat) (P : Problem) :=
  P.alphabet = [] ∧ (∃ a, P.unknowns = [a] ∧ UsesOnly j a ∧ a.order = n) ∧
  P.result = Result j ∧ P.result.order = 3 ∧ HEq P.rhs (target j) ∧
  All (Bound j n) P.lhs ∧ All (Bound j n) P.rhs

def Single (j : Nat) (P : Problem) :=
  Restricted j 9 P ∧ ∃ (T : Ty) (v w : Tm (Scope j) (Ask j T)),
    T.order = 7 ∧ P = ⟨[Subject j T],Result j,sole v,target j⟩ ∧
    Conv (sole v) (sole w) ∧ Long (sole w)

def PureSolves (j n : Nat) (P : Problem) :=
  ∃ σ : Candidate P, Solves P σ ∧ ∀ {a} (i : Var P.unknowns a), All (Bound j n) (σ i)

theorem restrict (j : Nat) (p : Tm [T] (Result j)) (k : All (Bound j n) p)
    (t : UsesOnly j T) (h : T.order = n) (d : 7 ≤ n) :
    Restricted j n ⟨[T],Result j,p,target j⟩ := by
  refine ⟨?_,⟨T,rfl,t,h⟩,rfl,rfl,HEq.rfl,k,target_ok j d⟩
  change symbols p ++ symbols (target j) = []
  rw [Fragment.symbols_nil k,Fragment.symbols_nil (target_ok j d)]
  rfl

theorem seven_shape (j : Nat) (M : Queue.Machine m) : Restricted j 7 (seven j M) :=
  restrict j _ (apply_term (show_ok j) (Fragment.weaken (rows_ok M)
    (fun p => widen p (Nat.le_refl _)))) (include_pure (Direct.fits_goal _).1)
      (Direct.goal_order (m+8)) (Nat.le_refl _)

theorem nine_shape (j : Nat) (M : Queue.Machine m) : Single j (nine j M) := by
  have t := (Direct.fits_goal (m+9)).1
  have h := Direct.goal_order (m+8)
  obtain ⟨w,c,l⟩ := normal_call (probe j (focus (rows M)))
  exact ⟨restrict j _ (once_ok j (rows_ok M) t h) (subject_bound j t h).1
    (subject_order h) (by decide),_,_,w,h,rfl,c,l⟩


theorem pure_seven (j : Nat) (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ PureSolves j 7 (seven j M) := by
  constructor
  · intro h
    obtain ⟨σ,v,g⟩ := (Direct.simple_reduction M).mp h
    exact ⟨σ,(marked_iff j (rows M) σ).mpr v,fun i =>
      Fragment.weaken (g i).1 (fun p => widen p (Nat.le_refl _))⟩
  · rintro ⟨σ,v,_⟩
    exact (seven_iff j M).mpr ⟨σ,v⟩

theorem pure_nine (j : Nat) (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ PureSolves j 9 (nine j M) := by
  constructor
  · intro h
    obtain ⟨p,u⟩ := (board_iff M).mp h
    let t := Direct.witness (m+9) p
    have c : Conv (plug t (rows M)) (Powers.numeral 2) :=
      Direct.solves (board M) (canonical (m+6)) p u
    refine ⟨push (choose j t) empty,(once_iff (rows M) _).mpr
      (choose_wins j _ _ t ((focus_iff _ _).mpr c)),?_⟩
    intro a i
    change Var [Subject j (Direct.Goal (m+9))] a at i
    cases i with
    | vz =>
      exact choose_ok j (Direct.every (Direct.simple_witness (m+9) p) (fun i => nomatch i))
        (Direct.fits_goal _).1 (Direct.goal_order (m+8))
    | vs i => cases i
  · rintro ⟨σ,v,_⟩
    exact (nine_iff j M).mpr ⟨σ,v⟩


/-! Count level zero literally in both encodings. This level refers
only to the unknown. Every binder in the equation has a higher level.
The argument of the call omits level zero even after readback. -/

def calls : Code → Nat
  | .var i => if i = 0 then 1 else 0
  | .con _ => 0
  | .lam t => calls t
  | .app _ f x => calls f + calls x

def Clear (s : Spine) := ∀ k, 0 < k → calls (s k) = 0

def Clean : (a : Ty) → Obj a → Prop
  | .atom _, v => Clear v
  | .arr a b, v => ∀ x, Clean a x → Clean b (v x)

theorem clear_bridge (a : Ty) :
    (∀ v, Clean a v → Clear ((bridge a).down v)) ∧
    (∀ s, Clear s → Clean a ((bridge a).up s)) := by
  induction a with
  | atom => exact ⟨fun _ p => p,fun _ p => p⟩
  | arr a b i k =>
    constructor
    · intro v h n d
      have u : Clear (fun _ => .var n) := fun _ _ => if_neg (Nat.ne_of_gt d)
      exact k.1 _ (h _ (i.2 _ u)) (n+1) (Nat.succ_pos _)
    · intro s h x u
      apply k.2
      intro n d
      exact congr (congrArg Nat.add (h n d)) (i.1 x u n d)

theorem clean_eval (v : Tm Γ a) (e : Assignment Tree Γ)
    (h : ∀ {b} (x : Var Γ b), Clean b (e x)) : Clean a (eval rigid e v) := by
  induction v with
  | var x => exact h x
  | con => exact (clear_bridge _).2 _ (fun _ _ => rfl)
  | app _ _ i k => exact i e h _ (k e h)
  | lam _ i =>
    intro x p
    apply i
    intro b y
    cases y with
    | vz => exact p
    | vs z => exact h z

theorem before (v : Tm Γ a) (ρ : Ren Γ Δ) (h : ∀ {b} (x : Var Γ b), 0 < (ρ x).level)
    (d : 0 < Δ.length) :
    calls (code (ren ρ v)) = 0 := by
  induction v generalizing Δ with
  | var x => exact if_neg (Nat.ne_of_gt (h x))
  | con => rfl
  | app _ _ i k => exact congr (congrArg Nat.add (i ρ h d)) (k ρ h d)
  | lam _ i =>
    apply i (rlift ρ) _ (Nat.succ_pos _)
    intro b x
    cases x with
    | vz => exact d
    | vs y => exact h y


theorem after_readback (v : Tm Γ a) (ρ : Ren Γ Δ)
    (h : ∀ {b} (x : Var Γ b), 0 < (ρ x).level) (d : 0 < Δ.length) :
    calls (nf (ren ρ v)) = 0 := by
  have p : Clean a (eval rigid reflectVars (ren ρ v)) := by
    rw [eval_ren]
    apply clean_eval
    intro b x
    exact (clear_bridge b).2 _ (fun _ _ => if_neg (Nat.ne_of_gt (h x)))
  exact (clear_bridge a).1 _ p _ d

theorem separated (j : Nat) (T : Ty) (x : Var (Scope j) a) :
    0 < (insert T j x).level := by
  cases x with
  | vz => exact Nat.succ_pos _
  | vs y => cases y with
    | vz => exact Nat.succ_pos _
    | vs z => cases z with
      | vz => exact Nat.succ_pos _
      | vs u => cases u

theorem nf_lam (v : Tm (a :: Γ) b) : nf (.lam v) = .lam (nf v) := by
  have e : @extend Γ a Tree ((bridge a).up (fun _ => .var Γ.length)) reflectVars =
      @reflectVars (a :: Γ) := by
    funext _ i
    cases i <;> rfl
  change Code.lam ((bridge b).down (eval rigid (extend _ reflectVars) v)
    (Γ.length+1)) = _
  rw [e]
  rfl

theorem Single.count {P : Problem} (h : Single j P) :
    calls (code P.lhs) = 1 ∧ calls (nf P.lhs) = 1 := by
  obtain ⟨_,t,v,_,_,rfl,_⟩ := h
  let ρ := @insert (Subject j t) j
  change calls (code (sole v)) = 1 ∧ calls (nf (sole v)) = 1
  unfold sole
  rw [nf_lam,nf_lam,nf_lam]
  change 1 + calls (code (ren ρ v)) = 1 ∧ 1 + calls (nf (ren ρ v)) = 1
  rw [before v ρ (separated _ _) (Nat.succ_pos _),
      after_readback v ρ (separated _ _) (Nat.succ_pos _)]
  exact ⟨rfl,rfl⟩

end Matching.Adversary.Marker
