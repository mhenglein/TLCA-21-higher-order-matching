import AdvMarker
import AdvDirectFragment

/-! # A single head call at order nine

Use f and x as parameters of the observer argument. Keeping the
observation at ground type fixes the result at order three. Index 0
uses one atom. Index 1 gives the exact earlier continuation target. -/

namespace Matching.Adversary.Marker

open Trim (C o U)
open Powers (numeral)
open Arena Arena.Paths Arena.Code
variable {Γ Δ : Ctx} {T a b : Ty} {j d m : Nat}

abbrev Args := [o,U]
abbrev Scope (j : Nat) := Env j o Args
abbrev Result (j : Nat) := U ⇒ o ⇒ (o ⇒ O j) ⇒ O j

def two : Tm Args o :=
  .app (.var (.vs .vz)) (.app (.var (.vs .vz)) (.var .vz))

def target (j : Nat) : Tm [] (Result j) := .lam (.lam (.lam (tag (ren shift two))))

theorem exact_target : target 1 = Pack.answer2 := rfl

def void : Ren [] Γ := fun i => nomatch i

def focus (p : Tm [T] C) : Tm Args (T ⇒ o) :=
  .lam (.app (.app (ren (rlift void) p)
    (.var (.vs (.vs .vz)))) (.var (.vs .vz)))

def insert (T : Ty) (j : Nat) : Ren (Scope j) [o ⇒ O j,o,U,T] :=
  rlift (rlift (rlift shift))

def sole (v : Tm (Scope j) (Ask j T)) : Tm [Subject j T] (Result j) :=
  .lam (.lam (.lam (.app (.var (.vs (.vs (.vs .vz))))
    (ren (insert (Subject j T) j) v))))

def once (j : Nat) (p : Tm [T] C) : Problem :=
  ⟨[Subject j T],Result j,sole (probe j (focus p)),target j⟩

theorem lam_iff (p q : Tm (a :: Γ) b) :
    Conv (.lam p) (.lam q) ↔ Conv p q := by
  refine ⟨fun h => by_eval ?_,Conv.lam⟩
  intro e
  have w := congrFun (h.semantic rigid (fun x => e (.vs x))) (e .vz)
  have env : @extend Γ a Tree (e .vz) (fun x => e (.vs x)) = @e := by
    funext _ i
    cases i <;> rfl
  change eval rigid (extend (e .vz) (fun x => e (.vs x))) p = eval rigid _ q at w
  rw [env] at w
  exact w

theorem subst_sole (σ : Sub [Subject j T] []) (v : Tm (Scope j) (Ask j T)) :
    sub σ (sole v) = .lam (.lam (.lam (.app (sub empty (σ .vz)) v))) := by
  have shift_empty {a : Ty} {Γ : Ctx} (t : Tm [] a) (ρ : Ren [] Γ) : ren ρ t = sub empty t := by
    have u := sub_ren t ρ vars
    rw [sub_id,empty_unique (fun x => vars (ρ x)) empty] at u
    exact u
  have i : (fun {b} (x : Var (Scope j) b) =>
      @slift _ _ (o ⇒ O j) (@slift _ _ o (@slift _ _ U σ)) _ (insert (Subject j T) j x)) = @vars (Scope j) := by
    funext _ x
    cases x with
    | vz => rfl
    | vs x => cases x with
      | vz => rfl
      | vs x => cases x with
        | vz => rfl
        | vs x => cases x
  unfold sole
  simp only [sub,sub_ren,i,sub_id]
  simp only [slift,ren_ren]
  rw [shift_empty]

theorem once_iff (p : Tm [T] C) (σ : Sub [Subject j T] []) :
    Solves (once j p) σ ↔ Conv (test (focus p) (σ .vz)) (tag (ren shift two)) := by
  change Conv (sub σ (sole _)) (target j) ↔ _
  rw [subst_sole,target,lam_iff,lam_iff,lam_iff]
  rfl

theorem eval_focus (p : Tm [T] C) (t : Tm [] T) (e : Assignment Tree Args)
    (d : Assignment Tree []) :
    eval rigid e (.app (focus p) (sub empty t)) =
      eval rigid d (plug t p) (e (.vs .vz)) (e .vz) := by
  rw [eval,closed rigid e t d,eval_plug rigid d t p d]
  change eval rigid (extend (eval rigid d t) e) (ren (rlift void) p)
    (e (.vs .vz)) (e .vz) = _
  rw [eval_ren]
  have h : (fun {b} (x : Var [T] b) => extend (eval rigid d t) e (rlift void x)) =
      @extend [] T Tree (eval rigid d t) d := by
    funext _ x
    cases x with
    | vz => rfl
    | vs x => cases x
  rw [h]

theorem focus_iff (p : Tm [T] C) (t : Tm [] T) :
    Conv (.app (focus p) (sub empty t)) two ↔ Conv (plug t p) (numeral 2) := by
  constructor
  · intro h
    apply by_eval
    intro d
    funext f x
    let e : Assignment Tree Args := extend (a := o) x (extend (a := U) f d)
    exact (eval_focus p t e d).symm.trans (h.semantic rigid e)
  · intro h
    apply by_eval
    intro e
    let d : Assignment Tree [] := fun i => nomatch i
    rw [eval_focus p t e d,h.semantic rigid d]
    rfl

theorem linearize (j : Nat) (p : Tm [T] C) :
    Solvable (once j p) ↔ Solvable ⟨[T],C,p,numeral 2⟩ := by
  constructor
  · rintro ⟨σ,h⟩
    obtain ⟨t,v⟩ := extract (focus p) two _ ((once_iff p σ).mp h)
    exact ⟨push t empty,(focus_iff _ _).mp v⟩
  · rintro ⟨σ,h⟩
    have eq : @push [] [] T (σ .vz) empty = @σ := by
      funext _ i
      cases i with
      | vz => rfl
      | vs i => cases i
    have p' : Conv (plug (σ .vz) p) (numeral 2) := by
      rw [plug,eq]
      exact h
    exact ⟨push (choose j (σ .vz)) empty,(once_iff p _).mpr
      (choose_wins j _ _ _ ((focus_iff _ _).mpr p'))⟩

/-! The earlier result type can already be recovered at order seven.
This version does not constrain the number of calls. -/

def showResult (j : Nat) : Tm Γ (C ⇒ Result j) :=
  .lam (.lam (.lam (.lam (.app (.var .vz) (.app (.app
    (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz)))) (.var (.vs .vz)))))))

def marked (j : Nat) (p : Tm [T] C) : Problem :=
  ⟨[T],Result j,.app (showResult j) p,target j⟩

theorem marked_iff (j : Nat) (p : Tm [T] C) (σ : Sub [T] []) :
    Solves (marked j p) σ ↔ Conv (sub σ p) (numeral 2) := by
  constructor
  · intro h
    apply Powers.recognize.mp
    have eq := h.semantic Powers.dark Powers.nil
    change eval Powers.dark Powers.nil (sub σ (.app (showResult j) p)) =
      eval Powers.dark Powers.nil (target j) at eq
    rw [sub] at eq
    exact congrArg (fun z : Powers.Model (Result j) => z Powers.up (some 0) id) eq
  · intro h
    change Conv (sub σ (.app (showResult j) p)) (target j)
    rw [sub]
    apply by_eval
    intro e
    rw [eval,h.semantic rigid e]
    rfl

def rows (M : Queue.Machine m) : Tm [Direct.Goal (m+9)] C :=
  Direct.checkList (board M) (canonical (m+6)) (.var .vz)
    (Pack.script (board M) (canonical (m+6)))

def seven (j : Nat) (M : Queue.Machine m) : Problem := marked j (rows M)
def nine (j : Nat) (M : Queue.Machine m) : Problem := once j (rows M)

theorem seven_iff (j : Nat) (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ Solvable (seven j M) := by
  rw [Direct.reduction M]
  exact exists_congr (fun σ => (marked_iff j (rows M) σ).symm)

theorem nine_iff (j : Nat) (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ Solvable (nine j M) :=
  (Direct.reduction M).trans (linearize j (rows M)).symm

/-! The argument is typed with only the three parameters in scope.
The unique head stays in place when we normalize that argument. -/

theorem rename_shape (v : Tm Γ a) (ρ : Ren Γ Δ) :
    (Long v → Long (ren ρ v)) ∧ (Head v → Head (ren ρ v)) := by
  induction v generalizing Δ with
  | var | con =>
    exact ⟨fun h => by cases h; exact .base (by simp only [ren]; constructor),
           fun _ => by simp only [ren]; constructor⟩
  | lam _ ih =>
    constructor
    · intro h
      cases h with
      | lam p => exact .lam ((ih (rlift ρ)).1 p)
    · intro h
      cases h
  | app f x ih kh =>
    have p : Head (.app f x) → Head (ren ρ (.app f x)) := by
      intro h
      cases h with
      | app l r => exact .app ((ih ρ).2 l) ((kh ρ).1 r)
    exact ⟨fun h => by cases h with | base e => exact .base (p e),p⟩

theorem normal_call (v : Tm (Scope j) (Ask j T)) :
    ∃ w : Tm (Scope j) (Ask j T), Conv (sole v) (sole w) ∧ Long (sole w) := by
  obtain ⟨w,h,l,_⟩ := normal_exists v
  exact ⟨w,.lam (.lam (.lam (.app (.refl _) (h.rename _)))),
    .lam (.lam (.lam (.base (.app (.var _) ((rename_shape w _).1 l)))))⟩

end Matching.Adversary.Marker

/-! ## Restrictions on the marked and single-call equations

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

theorem separated (j : Nat) (T : Ty) (x : Var (Scope j) a) :
    0 < (insert T j x).level := by
  cases x with
  | vz => exact Nat.succ_pos _
  | vs y => cases y with
    | vz => exact Nat.succ_pos _
    | vs z => cases z with
      | vz => exact Nat.succ_pos _
      | vs u => cases u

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
