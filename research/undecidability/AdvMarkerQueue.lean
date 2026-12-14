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
