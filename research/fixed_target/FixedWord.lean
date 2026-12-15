import FixedOnce

/-! # Testing Church one at a ground application

A closed Church term t gives back f x on a suitable open pair f, x
exactly when it is Church one. Use this test inside the binders of
the target. It introduces no new occurrences of the unknown. -/
namespace Matching.Fixed.Functional

open Adversary
open Adversary.Trim (C one)
open Adversary.Powers (Counts Model nil dark up numeral)
open Scan (O D One)
open Interpolation (domains)
variable {Γ Δ : Ctx} {S T : Ty}

/-- It is enough to realize successor and any finite starting value.
The argument also covers candidates that use arbitrary constants. -/
def Step (f : Tm Γ D) (x : Tm Γ O) : Prop :=
  ∃ (e : Assignment Counts Γ) (i : Nat), eval dark e f = up ∧ eval dark e x = some i

theorem recognize (t : Tm [] C) {f : Tm Γ D} {x : Tm Γ O} (s : Step f x) :
    Conv (.app (.app (sub empty t) f) x) (.app f x) ↔ Conv t one := by
  constructor
  · rintro h
    obtain ⟨e,i,a,b⟩ := s
    have r : eval dark nil t up (some i) = some (i+1) := by
      have k := h.semantic dark e
      erw [eval,eval,eval,Marker.closed dark e t nil,a,b] at k
      exact k
    rcases Powers.shape t with d|⟨n,v⟩
    · erw [d] at r
      cases r
    · have c (m : Nat) : Powers.power up m (some i) = some (i+m) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Powers.power,ih]; rfl
      erw [v.semantic dark,Powers.eval_numeral,c] at r
      have hn : n = 1 := Nat.add_left_cancel (Option.some.inj r)
      subst n
      exact v
  · intro h
    apply by_eval
    intro e
    erw [eval,eval,Marker.closed rigid e t reflectVars,h.semantic rigid]
    rfl

/-- A fixed closed context. The Church term occupies one argument slot. -/
def insert (f : Tm Γ D) (x : Tm Γ O) (t : Tm Δ C) : Tm Δ (domains Γ O) :=
  wrap Γ (.app (.app (ren (right Γ) t) (ren (left Δ) f)) (ren (left Δ) x))

def frame (f : Tm Γ D) (x : Tm Γ O) : Tm [] (C ⇒ domains Γ O) :=
  .lam (insert f x (.var .vz))

theorem place (f : Tm Γ D) (x : Tm Γ O) (t : Tm Δ C) :
    Conv (.app (sub empty (frame f x)) t) (insert f x t) := by
  apply (Conv.beta _ _).trans
  rw [sub_sub]
  have h : (fun {a} (i : Var [C] a) => sub (Matching.single t) (slift empty i)) =
      @push [] Δ C t empty := by
    funext _ i
    cases i with
    | vz => rfl
    | vs i => cases i
  rw [h]
  unfold insert
  erw [wrap_sub,sub,sub,ren,sub,under_right,sub_ren,sub_ren]
  have k : (fun {a} (j : Var Γ a) => under Γ (push t empty) (left [C] j)) =
      @Live.asSub Γ (Γ ++ Δ) (left Δ) := by
    funext _ j
    exact under_left _ j
  erw [k,Live.as_ren,Live.as_ren]
  exact .refl _

theorem inserted (f : Tm Γ D) (x : Tm Γ O) (t : Tm [] C) :
    insert f x t = Interpolation.close (.app (.app (sub empty t) f) x) := by
  rw [← wrapEmpty_close]
  unfold wrapEmpty insert
  erw [ren,ren,ren_sub]
  have h := empty_unique (fun i => ren (left []) (empty i)) (Live.asSub (right Γ))
  erw [h,Live.as_ren]
  rfl

theorem test {f : Tm Γ D} {x : Tm Γ O} (s : Step f x) (t : Tm [] C) :
    Conv (.app (frame f x) t) (Interpolation.close (.app f x)) ↔ Conv t one := by
  have k := place f x t
  rw [empty_unique empty vars,sub_id,inserted] at k
  exact Iff.trans ⟨fun h => k.symm.trans h,fun h => k.trans h⟩ (close_eq.trans (recognize t s))


def Context (Γ : Ctx) := ∀ {a}, Var Γ a → One a

theorem wrap_uses (g : Context Γ) (t : Tm (Γ ++ Δ) S) (h : Uses [] t) :
    Uses [] (wrap Γ t) := by
  induction Γ generalizing S with
  | nil => exact h
  | cons _ _ ih => exact ih (fun x => g (.vs x)) (.lam t) ⟨g .vz,h⟩

theorem frame_uses {f : Tm Γ D} {x : Tm Γ O} (g : Context Γ)
    (a : Uses [] f) (b : Uses [] x) : Uses [] (frame f x) :=
  ⟨church_ok,wrap_uses g _ ⟨⟨church_ok,(uses_ren _ _ _).mpr a⟩,(uses_ren _ _ _).mpr b⟩⟩

theorem wrap_count (t : Tm (Γ ++ Δ) S) :
    Marker.calls (nf (wrap Γ t)) = Marker.calls (nf t) := by
  induction Γ generalizing S with
  | nil => rfl
  | cons _ _ ih => erw [wrap,ih,Marker.nf_lam]; rfl

theorem raised (j : Var Γ S) : 0 < (left [T] j).level := by
  induction j with
  | vz => simp [left,Var.level]
  | vs _ ih => exact ih

theorem root (Γ : Ctx) : (right (Γ := [T]) Γ (.vz : Var [T] T)).level = 0 := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem apply_outer (f : Tm Γ D) (x : Tm Γ O) (k : Tm [O,D] (Ask T)) :
    Conv (.app (.app (ren (right Γ) (Numeral.outer k)) (ren (left [Judge T]) f))
        (ren (left [Judge T]) x))
      (.app (.var (right Γ .vz)) (ren (left [Judge T]) (sub (push x (push f empty)) k))) := by
  apply by_eval
  intro e
  let l : Assignment Tree Γ := fun i => e (left [Judge T] i)
  let a := eval rigid l f
  let b := eval rigid l x
  let z : Assignment Tree [Judge T] := fun i => e (right Γ i)
  let v := @extend [D,Judge T] O Tree b (extend (a := D) a z)
  have h : (fun {s} (i : Var [O,D] s) => v (rlift (rlift shift) i)) =
      (fun {s} (i : Var [O,D] s) => eval rigid l (push x (push f empty) i)) := by
    funext s i
    cases i with
    | vz => rfl
    | vs i => cases i with
      | vz => rfl
      | vs i => cases i
  erw [eval,eval,eval_ren,eval_ren,eval_ren,eval,eval_ren,eval_sub]
  change e (right Γ .vz) (eval rigid v (ren (rlift (rlift shift)) k)) = _
  erw [eval_ren,h]
  rfl

/-- Both counts survive the fixed outer context, even if f or x
has arbitrarily many internal calls to its own bound variables. -/
theorem single (f : Tm Γ D) (x : Tm Γ O) (k : Tm [O,D] (Ask T)) :
    let l := Tm.app (sub empty (frame f x)) (Numeral.outer k)
    Marker.calls (code l) = 1 ∧ Marker.calls (nf l) = 1 := by
  constructor
  · have a := Marker.before (frame f x) (Numeral.keep (Γ := [Judge T]))
      (fun i => nomatch i) (Nat.succ_pos _)
    rw [← Live.as_ren,empty_unique (Live.asSub Numeral.keep) empty] at a
    exact (congr (congrArg Nat.add a) (Numeral.single k).1).trans rfl
  · erw [(place f x (Numeral.outer k)).same_nf,insert,wrap_count,(apply_outer f x k).same_nf]
    let arg := sub (push x (push f empty)) k
    have d : 0 < (Γ ++ [Judge T]).length := by simp
    have c := Marker.after_readback arg (left [Judge T]) (fun j => raised j) d
    change (if (right (Γ := [Judge T]) Γ (.vz : Var [Judge T] (Judge T))).level = 0
      then 1 else 0) + Marker.calls (nf (ren (left [Judge T]) arg)) = 1
    rw [root,c]
    rfl


/-- A closed context that asks for Church one. Its argument may be
the product itself (order five) or its one-call version (order seven). -/
structure Site (u : Tm [] S) where
  hole : Tm [] (C ⇒ S)
  pure : Uses [] hole
  exactTest : ∀ t : Tm [] C, Conv (.app hole t) u ↔ Conv t one
  count : ∀ {A} (k : Tm [O,D] (Ask A)),
    let l := Tm.app (sub empty hole) (Numeral.outer k)
    Marker.calls (code l) = 1 ∧ Marker.calls (nf l) = 1

def Site.move {u v : Tm [] S} (a : Site u) (h : Conv u v) : Site v where
  hole := a.hole
  pure := a.pure
  exactTest t := Iff.trans ⟨fun p => p.trans h.symm,fun p => p.trans h⟩ (a.exactTest t)
  count := a.count

def site {f : Tm Γ D} {x : Tm Γ O} (s : Step f x) (g : Context Γ)
    (a : Uses [] f) (b : Uses [] x) : Site (Interpolation.close (.app f x)) where
  hole := frame f x
  pure := frame_uses g a b
  exactTest := test s
  count := single f x

/- Assign successor to every unary head and ignore all arguments
before the final one. A pure operand always gives a finite counter. -/
def point : (a : Ty) → Model a
  | .atom _ => some 0
  | .arr (.atom _) (.atom _) => up
  | .arr _ b => fun _ => point b

def points : Assignment Counts Γ := fun {a} _ => point a

def Finite : (a : Ty) → Model a → Prop
  | .atom _, v => ∃ i, v = some i
  | .arr a b, f => ∀ x, Finite a x → Finite b (f x)

theorem finite_point (a : Ty) : Finite a (point a) := by
  induction a with
  | atom => exact ⟨0,rfl⟩
  | arr s t _ e =>
    intro x r
    cases s with
    | arr => exact e
    | atom =>
      cases t with
      | arr => exact e
      | atom =>
        obtain ⟨i,h⟩ := r
        subst x
        exact ⟨i+1,rfl⟩

theorem finite_eval (t : Tm Γ S) (p : Uses [] t) (e : Assignment Counts Γ)
    (c : ∀ {b} (i : Var Γ b), Finite b (e i)) : Finite S (eval dark e t) := by
  induction t with
  | var i => exact c i
  | con => cases p.2
  | app _ _ l r => exact l p.1 e c _ (r p.2 e c)
  | lam _ ih =>
    intro x v
    apply ih p.2 (extend x e)
    intro _ j
    cases j with
    | vz => exact v
    | vs j => exact c j

theorem head_point (f : Tm Γ S) (p : Uses [] f) (h : Head f) :
    ∀ a b, S = a ⇒ b → eval dark points f = point S := by
  induction f with
  | var => exact fun _ _ _ => rfl
  | con => cases p.2
  | lam => cases h
  | @app _ s t f x l _ =>
    cases h with
    | app y _ =>
      rintro a b rfl
      rw [eval,l p.1 y _ _ rfl]
      cases s <;> rfl

theorem head_step (f : Tm Γ D) (x : Tm Γ O) (h : Head f)
    (a : Uses [] f) (b : Uses [] x) : Step f x := by
  obtain ⟨i,v⟩ := finite_eval x b points (fun _ => finite_point _)
  exact ⟨points,i,head_point f a h _ _ rfl,v⟩


/- In a pure long form of order at most three, every application
at the root of the ground body takes a ground argument. -/
def Low (Γ : Ctx) := ∀ {a}, Var Γ a → a.order ≤ 2

theorem head_order (f : Tm Γ S) (p : Uses [] f) (h : Head f) (g : Low Γ) :
    S.order ≤ 2 := by
  induction f with
  | var i => exact g i
  | con => cases p.2
  | lam => cases h
  | app _ _ l _ =>
    cases h with
    | app s _ => exact Nat.le_trans (Nat.le_max_right _ _) (l p.1 s g)

theorem unit_domain (e : One S) (h : S.order ≤ 1) : S = Scan.O := by
  cases S with
  | atom i => rw [show i = 0 from e]
  | arr a b =>
    have q : a.order + 1 ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) h
    cases a <;> simp [Ty.order] at q

theorem find (t : Tm Γ S) (p : Uses [] t) (l : Long t)
    (g : Context Γ) (d : Low Γ) (r : S.order ≤ 3) (h : Cellular.terminal (code t) = false) :
    Nonempty (Site (Interpolation.close t)) := by
  induction t with
  | var => cases h
  | con => cases p.2
  | @lam a _ b t ih =>
    have q : a.order ≤ 2 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_max_left _ _) r)
    have v : b.order ≤ 3 := Nat.le_trans (Nat.le_max_right _ _) r
    cases l with
    | lam s =>
      refine ih p.2 s ?_ ?_ v h
      · intro _ j
        cases j with
        | vz => exact p.1
        | vs i => exact g i
      · intro _ j
        cases j with
        | vz => exact q
        | vs i => exact d i
  | @app Γ a b f x _ _ =>
    cases l with
    | @base _ i _ k =>
      have e : i = 0 := use_type p
      subst i
      cases k with
      | app n _ =>
        have z : a.order ≤ 1 :=
          Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_max_left _ _) (head_order f p.1 n d))
        have q : a = Scan.O := unit_domain (use_type p.2) z
        subst a
        exact ⟨site (head_step f x n p.1 p.2) g p.1 p.2⟩


/- Verify purity after normalization as well as on the written target.
Application domains are stored in Code. Lambda domains come from S. -/
def Plain : Code → Prop
  | .var _ => True
  | .con _ => False
  | .lam t => Plain t
  | .app a f x => One a ∧ Plain f ∧ Plain x

def Good : (a : Ty) → Obj a → Prop
  | .atom _, v => ∀ n, Plain (v n)
  | .arr a b, f => ∀ x, Good a x → Good b (f x)

theorem plain_bridge (a : Ty) (p : One a) :
    (∀ v, Good a v → ∀ n, Plain ((bridge a).down v n)) ∧
    (∀ t, (∀ n, Plain (t n)) → Good a ((bridge a).up t)) := by
  induction a with
  | atom => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b l r =>
    constructor
    · intro v h n
      exact (r p.2).1 _ (h _ ((l p.1).2 (fun _ => .var n) (fun _ => True.intro))) (n+1)
    · intro t h v q
      exact (r p.2).2 _ (fun n => ⟨p.1,h n,(l p.1).1 _ q n⟩)

theorem plain_eval (t : Tm Γ S) (p : Uses [] t) (e : Assignment Tree Γ)
    (k : ∀ {b} (j : Var Γ b), Good b (e j)) : Good S (eval rigid e t) := by
  induction t with
  | var j => exact k j
  | con => cases p.2
  | app _ _ l r => exact l p.1 e k _ (r p.2 e k)
  | lam _ ih =>
    intro x h
    apply ih p.2 (extend x e)
    intro _ j
    cases j with
    | vz => exact h
    | vs j => exact k j

theorem plain_nf (t : Tm [] S) (p : Uses [] t) : Plain (nf t) :=
  (plain_bridge S (use_type p)).1 _ (plain_eval t p reflectVars (fun i => nomatch i)) 0

theorem plain_code (t : Tm Γ S) (p : One S) (h : Plain (code t)) : Uses [] t := by
  induction t with
  | var => exact p
  | con => cases h
  | app _ _ l r => exact ⟨l ⟨h.1,p⟩ h.2.1,r h.1 h.2.2⟩
  | lam _ ih => exact ⟨p.1,ih p.2 h⟩

theorem locate (u : Tm [] S) (p : Uses [] u) (r : S.order ≤ 3)
    (h : Cellular.terminal (nf u) = false) : Nonempty (Site u) := by
  obtain ⟨t,e,l,c⟩ := normal_exists u
  have k := plain_nf u p
  rw [← c] at k h
  obtain ⟨s⟩ := find t (plain_code t (use_type p) k) l (fun i => nomatch i)
    (fun i => nomatch i) r h
  exact ⟨s.move e.symm⟩

end Matching.Fixed.Functional
