import FixedWordScope
import HeadLabels

/-! # A non-closed argument suffices for hardness at every order

Propagate the test at a deepest such argument to the outside. Keep
the original closed target. A normal witness for each replaced subtree
also tracks the literal occurrence at level zero through normalization. -/
namespace Matching.Fixed.Functional

open Adversary
open Adversary.Trim (C one)
open Scan (O D One)
open Saturation (Form)

variable {Γ Δ : Ctx} {S T : Ty} {q : Bool}

def fill : (Γ : Ctx) → Tm [] C → Sub (Γ ++ [C]) Γ
  | [], t => Matching.single t
  | _ :: Γ, t => slift (fill Γ t)

theorem fill_left (t : Tm [] C) (x : Var Γ S) : fill Γ t (left [C] x) = .var x := by
  induction x with
  | vz => rfl
  | vs x ih => rw [left,fill,slift,ih]; rfl

theorem fill_fixed (t : Tm [] C) (u : Tm Γ S) : sub (fill Γ t) (ren (left [C]) u) = u := by
  rw [sub_ren]
  have h : (fun {a} (j : Var Γ a) => fill Γ t (left [C] j)) = @vars Γ :=
    funext fun _ => funext (fill_left t)
  rw [h,sub_id]

theorem fill_right (t : Tm [] C) (Γ : Ctx) :
    fill Γ t (right Γ .vz) = sub empty t := by
  induction Γ with
  | nil => rw [empty_unique empty vars,sub_id]; rfl
  | cons a Γ ih =>
    rw [right,fill,slift,ih,ren_sub]
    exact congrArg (fun σ : @Sub [] (a :: Γ) => sub (fun j => σ j) t)
      (empty_unique _ empty)

def applyTo (v : Tm (Γ ++ [C]) S) (t : Tm Δ C) :=
  sub (under Γ (push t empty)) v

theorem apply_fixed (t : Tm Δ C) (u : Tm Γ S) :
    applyTo (ren (left [C]) u) t = ren (left Δ) u := by
  rw [applyTo,sub_ren]
  have h : (fun {a} (j : Var Γ a) => under Γ (push t empty) (left [C] j)) =
      @Live.asSub Γ (Γ ++ Δ) (left Δ) := funext fun _ => funext (under_left _)
  rw [h,Live.as_ren]

theorem apply_app (t : Tm Δ C) (f : Tm (Γ ++ [C]) (T ⇒ S)) (x : Tm (Γ ++ [C]) T) :
    applyTo (.app f x) t = .app (applyTo f t) (applyTo x t) := rfl

theorem apply_hole (t : Tm Δ C) (Γ : Ctx) :
    applyTo (.var (right Γ .vz)) t = ren (right Γ) t :=
  under_right Γ (push t empty) .vz

def once (v : Tm (Γ ++ [C]) S) (q : Bool) := ∀ {A} (k : Tm [O,D] (Ask A)),
  ∃ w, Conv (applyTo v (Numeral.outer k)) w ∧ Form w q ∧ Marker.calls (code w) = 1

def Replaces (u : Tm Γ S) (q : Bool) : Prop :=
  ∃ v : Tm (Γ ++ [C]) S, Uses [] v ∧ once v q ∧ ∀ t : Tm [] C,
    ∃ w, Conv (sub (fill Γ t) v) w ∧ Form w q ∧ (w = u ↔ Conv t one)

theorem normalized {v u : Tm Γ S} (l : Long u) (p : Conv v u ↔ Conv t one) :
    ∃ w, Conv v w ∧ Form w true ∧ (w = u ↔ Conv t one) := by
  obtain ⟨w,e,b,h⟩ := normal_exists v
  exact ⟨w,e,b,⟨fun k => p.mp (k ▸ e),fun a => code_inj
    (h.trans ((p.mpr a).same_nf.trans ((Tally.long_code _).1 l)))⟩⟩

theorem Replaces.start {u : Tm Γ O} (l : Long u) (s : Slot u) : Replaces u true := by
  obtain ⟨f,x,p,h,b,c⟩ := s.ground
  refine ⟨.app (.app (.var (right Γ .vz)) (ren (left [C]) f)) (ren (left [C]) x),
    ⟨⟨church_ok,(uses_ren _ _ _).mpr p⟩,(uses_ren _ _ _).mpr h⟩,?_,?_⟩
  · intro A k
    let arg := sub (push x (push f empty)) k
    have d : 0 < (Γ ++ [Judge A]).length := by simp
    have n := Marker.after_readback arg (left [Judge A]) (fun j => raised j) d
    have e := apply_outer f x k
    erw [apply_app,apply_app,apply_fixed,apply_fixed,apply_hole]
    obtain ⟨w,a,z,r⟩ := normal_exists
      (Tm.app (.app (ren (right Γ) (Numeral.outer k)) (ren (left [Judge A]) f))
        (ren (left [Judge A]) x))
    refine ⟨w,a,z,?_⟩
    erw [r,e.same_nf]
    change (if (right (Γ := [Judge A]) Γ (.vz : Var [Judge A] (Judge A))).level = 0
      then 1 else 0) + Marker.calls (nf (ren (left [Judge A]) arg)) = 1
    rw [root,n]
    rfl
  · intro t
    apply normalized l
    erw [sub,sub,sub,fill_right,fill_fixed,fill_fixed]
    exact Iff.trans ⟨fun y => y.trans c.symm,fun y => y.trans c⟩ (recognize t b)

theorem Replaces.bind {u : Tm (T :: Γ) S} (r : Replaces u true) (p : One T) :
    Replaces (.lam u) true := by
  obtain ⟨v,h,b,e⟩ := r
  refine ⟨.lam v,⟨p,h⟩,?_,?_⟩
  · intro A k
    obtain ⟨w,c,l,d⟩ := b k
    exact ⟨.lam w,.lam c,Long.lam l,d⟩
  · intro t
    obtain ⟨w,c,l,d⟩ := e t
    exact ⟨.lam w,.lam c,Long.lam l,⟨fun j => d.mp (Tm.lam.inj j),
      fun j => congrArg Tm.lam (d.mpr j)⟩⟩

theorem Replaces.base {u : Tm Γ O} (r : Replaces u false) : Replaces u true := by
  obtain ⟨v,h,b,e⟩ := r
  refine ⟨v,h,?_,?_⟩
  · intro A k
    obtain ⟨w,c,l,d⟩ := b k
    exact ⟨w,c,Long.base l,d⟩
  · intro t
    obtain ⟨w,c,l,d⟩ := e t
    exact ⟨w,c,Long.base l,d⟩

theorem fixed_renamed (u : Tm Γ S) (t : Tm [T] C) :
    Conv (applyTo (ren (left [C]) u) t) (ren (left [T]) u) ∧
    Marker.calls (code (ren (left [T]) u)) = 0 := by
  rw [apply_fixed]
  exact ⟨.refl _,Marker.before u (left [T]) (fun j => raised j) (by simp)⟩

theorem Replaces.fn {f : Tm Γ (T ⇒ S)} (r : Replaces f false)
    {x : Tm Γ T} (p : Uses [] x) (l : Long x) : Replaces (.app f x) false := by
  obtain ⟨v,h,b,e⟩ := r
  refine ⟨.app v (ren (left [C]) x),⟨h,(uses_ren _ _ _).mpr p⟩,?_,?_⟩
  · intro A k
    obtain ⟨w,c,y,d⟩ := b k
    obtain ⟨a,m⟩ := fixed_renamed x (Numeral.outer k)
    exact ⟨.app w _,.app c a,Head.app y ((Cellular.keeps _ _).1 l),
      (congr (congrArg Nat.add d) m).trans rfl⟩
  · intro t
    obtain ⟨w,c,y,d⟩ := e t
    rw [sub,fill_fixed]
    exact ⟨.app w x,.app c (.refl _),Head.app y l,
      ⟨fun j => d.mp (eq_of_heq (Tm.app.inj j).2.1),fun j => congrArg (fun z => Tm.app z x) (d.mpr j)⟩⟩

theorem Replaces.arg {x : Tm Γ T} (r : Replaces x true)
    {f : Tm Γ (T ⇒ S)} (p : Uses [] f) (l : Head f) : Replaces (.app f x) false := by
  obtain ⟨v,h,b,e⟩ := r
  refine ⟨.app (ren (left [C]) f) v,⟨(uses_ren _ _ _).mpr p,h⟩,?_,?_⟩
  · intro A k
    obtain ⟨w,c,y,d⟩ := b k
    obtain ⟨a,m⟩ := fixed_renamed f (Numeral.outer k)
    exact ⟨.app _ w,.app a c,Head.app ((Cellular.keeps _ _).2 l) y,
      (congr (congrArg Nat.add m) d).trans rfl⟩
  · intro t
    obtain ⟨w,c,y,d⟩ := e t
    rw [sub,fill_fixed]
    exact ⟨.app f w,.app (.refl _) c,Head.app l y,
      ⟨fun j => d.mp (eq_of_heq (Tm.app.inj j).2.2),fun j => congrArg (Tm.app f) (d.mpr j)⟩⟩


/-- A bad edge is either in a child or at the present head.
When rebuilding the spine from the left, a Slot waits for any
remaining arguments until the result type becomes ground. -/
theorem find_edge (v : Tm Γ S) (p : Uses [] v) (z : localArgs Γ.length (code v) = false) :
    (Long v → Replaces v true) ∧ (Head v → Replaces v false ∨ Slot v) := by
  induction v with
  | var | con => cases z
  | lam _ ih =>
    refine ⟨?_,by intro k; cases k⟩
    intro l
    cases l with
    | lam b => exact (ih p.2 z |>.1 b).bind p.1
  | @app Γ t s f x a b =>
    have step (h : Head (.app f x)) : Replaces (.app f x) false ∨ Slot (.app f x) := by
      cases h with
      | app l r =>
        cases u : localArgs Γ.length (code f) with
        | false =>
          rcases (a p.1 u).2 l with m|m
          · exact .inl (m.fn p.2 r)
          · exact .inr (m.ap p.2)
        | true =>
          cases w : localArgs Γ.length (code x) with
          | false => exact .inl (((b p.2 w).1 r).arg p.1 l)
          | true =>
            simp only [code,localArgs,u,w,Bool.true_and] at z
            exact .inr (slot f x p.1 l p.2 r w z)
    refine ⟨?_,step⟩
    intro m
    cases m with
    | @base _ i _ h =>
      have eq : i = 0 := use_type p
      subst i
      rcases step h with g|g
      · exact g.base
      · exact Replaces.start (.base h) g

theorem Replaces.close {v : Tm [] S} (s : Replaces v true) (l : Long v) : Nonempty (Site v) := by
  obtain ⟨w,p,m,h⟩ := s
  refine ⟨⟨.lam w,⟨church_ok,p⟩,?_,?_⟩⟩
  · intro t
    obtain ⟨u,a,k,d⟩ := h t
    have e : Conv (.app (.lam w) t) u := (Conv.beta w t).trans a
    constructor
    · intro c
      apply d.mp
      exact code_inj (((Tally.long_code _).1 k).symm.trans
        ((e.symm.trans c).same_nf.trans ((Tally.long_code _).1 l)))
    · intro c
      exact (d.mpr c) ▸ e
  · intro A t
    have r := Marker.before (.lam w) (Numeral.keep (Γ := [Judge A]))
      (fun i => nomatch i) (Nat.succ_pos _)
    rw [← Live.as_ren,empty_unique (Live.asSub Numeral.keep) empty] at r
    refine ⟨(congr (congrArg Nat.add r) (Numeral.single t).1).trans rfl,?_⟩
    obtain ⟨u,c,b,n⟩ := m t
    have e : Conv (.app (sub empty (.lam w)) (Numeral.outer t)) u := by
      apply (Conv.beta _ _).trans
      rw [sub_sub]
      have a : (fun {a} (i : Var [C] a) =>
          sub (Matching.single (Numeral.outer t)) (slift empty i)) =
          @push [] [Judge A] C (Numeral.outer t) empty := by
        funext _ i
        cases i with
        | vz => rfl
        | vs i => cases i
      rw [a]
      exact c
    exact (congrArg Marker.calls (e.same_nf.trans ((Tally.long_code _).1 b))).trans n


theorem locate_edge (u : Tm [] S) (p : Uses [] u) (z : localArgs 0 (nf u) = false) :
    Nonempty (Site u) := by
  obtain ⟨v,c,l,r⟩ := normal_exists u
  have h := plain_nf u p
  rw [← r] at h z
  obtain ⟨a⟩ := ((find_edge v (plain_code v (use_type p) h) z).1 l).close l
  exact ⟨a.move c.symm⟩

/-- No order bound on the fixed target. -/
theorem hard_edge {u : Tm [] S} (p : Uses [] u) (z : localArgs 0 (nf u) = false) :
    Hard (Restricted u 5) ∧ Hard (Single u) := by
  obtain ⟨a⟩ := locate_edge u p z
  exact ⟨fifth a p,seventh a p⟩

/- The two fourth-order examples differ in the binder used as
the head of the child. In nested the two outer heads coincide. -/
def selfArg : Tm [] ((D ⇒ O) ⇒ O) :=
  .lam (.app (.var .vz) (.lam (.var .vz)))

def captured : Tm [] ((D ⇒ O) ⇒ D) :=
  .lam (.lam (.app (.var (.vs .vz)) (.lam (.var (.vs .vz)))))

def nested : Tm [] ((D ⇒ O) ⇒ O) :=
  .lam (.app (.var .vz) (.lam (.app (.var (.vs .vz)) (.lam (.var .vz)))))

theorem self_arg : localArgs 0 (nf selfArg) = true := rfl

theorem captured_hard : Hard (Restricted captured 5) ∧ Hard (Single captured) :=
  hard_edge (by simp [captured,Uses,Scan.One,D,Scan.O]) rfl

theorem nested_hard : Hard (Restricted nested 5) ∧ Hard (Single nested) :=
  hard_edge (by simp [nested,Uses,Scan.One,D,Scan.O]) rfl


/-- The top argument is closed. The failing edge is inside its own
body, on the left of a later, closed argument. -/
def middle : Tm [] ((((D ⇒ D ⇒ O) ⇒ D) ⇒ O) ⇒ O) :=
  .lam (.app (.var .vz) (.lam (.lam
    (.app (.app (.var (.vs .vz)) (.lam (.var (.vs .vz)))) (.lam (.var .vz))))))

theorem middle_hard : Hard (Restricted middle 5) ∧ Hard (Single middle) :=
  hard_edge (by simp [middle,Uses,Scan.One,D,Scan.O]) rfl

end Matching.Fixed.Functional
