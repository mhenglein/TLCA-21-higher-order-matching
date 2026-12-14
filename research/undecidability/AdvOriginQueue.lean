import AdvOriginOnce
import Neutral

/-! # A single head occurrence before and after normalization -/

/-! Mark precisely the observations of numeral two. The origin
    lemma then extracts an argument giving that numeral directly. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}

def tint (i : Tag) : Tag := if i = some 2 then some 0 else none

def isTwo (i : Tag) := decide (i = some 2)
def matchesTwo (x : Model C) := isTwo (observeEnd x)

theorem tint_test (i : Tag) : tint i = if isTwo i then some 0 else none := by
  simp [isTwo,tint]

theorem tint_iff (i : Tag) : tint i = some 0 ↔ i = some 2 := by
  by_cases h : i = some 2 <;> simp [tint,h]

theorem pure_C : Arena.Pure C := ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem observe_map :
    Map tint EndObs observeEnd (mark matchesTwo (some 0)) := by
  intro x y h
  cases (map_pure pure_C _ _).mp h
  change tint (observeEnd x) = if matchesTwo x then some 0 else none
  exact tint_test _

def ask (q : Tm [] (Reader T C)) : Model (Ask T) :=
  fun x => eval dark nil q x observeEnd

theorem ask_map (q : Tm [] (Reader T C)) :
    Map tint (Ask T) (ask q) (query q matchesTwo (some 0)) :=
  fun _ _ h => map_closed (φ := tint) rfl q _ _ h _ _ observe_map

theorem wins_iff (q : Tm [] (Reader T C)) :
    Wins q matchesTwo ↔ ∃ t : Tm [] T, ask q (eval dark nil t) = some 2 := by
  apply exists_congr
  intro t
  have a : tint (ask q (eval dark nil t)) =
      eval dark nil q (eval dark nil t) (mark matchesTwo (some 0)) :=
    ask_map q _ _ (map_closed rfl t)
  rw [← a]
  exact tint_iff _

theorem extract (q : Tm [] (Reader T C)) (z : Tm [] (Ask (Ask T)))
    (h : eval dark nil z (ask q) = some 2) : ∃ t : Tm [] T, ask q (eval dark nil t) = some 2 := by
  have a : tint (eval dark nil z (ask q)) =
      eval dark nil z (query q matchesTwo (some 0)) :=
    map_closed rfl z _ _ (ask_map q)
  rw [h] at a
  exact (wins_iff q).mp (origin q pure_C z (j := 0) a.symm)

end Matching.Adversary.Origin

/-! Exactly one head call to Z under three binders. Its single argument
    can depend on these three variables but cannot mention Z. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}
open Arena.Code
variable {A : Nat → Type} {K : Constants A}

abbrev Subject (T : Ty) := Ask (Ask T)
abbrev Scope (T : Ty) := [T,o ⇒ Ans,o,U,Subject T]

def subject (q : Tm [] (Reader T C)) : Tm [Subject T] Pack.Result :=
  .lam (.lam (.lam (.app (.var (.vs (.vs (.vs .vz))))
    (.lam (.app (.app (sub empty q) (.var .vz))
      (.lam (.app (.var (.vs (.vs .vz))) (.app
        (.app (.var .vz) (.var (.vs (.vs (.vs (.vs .vz))))))
          (.var (.vs (.vs (.vs .vz))))))))))))

def once (q : Tm [] (Reader T C)) : Problem :=
  ⟨[Subject T],Pack.Result,subject q,Pack.answer2⟩

def choose (t : Tm [] T) : Tm [] (Subject T) :=
  .lam (.app (.var .vz) (sub empty t))

theorem eval_const (K : Constants A) (e : Assignment A Γ) (t : Tm [] a)
    (v : Assignment A []) : eval K e (sub empty t) = eval K v t := by
  rw [eval_sub]
  congr 1
  funext _ i
  cases i

theorem eval_subject (K : Constants A) (e : Assignment A [Subject T])
    (q : Tm [] (Reader T C)) (v : Assignment A [])
    (f : Val A U) (x : Val A o) (g : Val A (o ⇒ Ans)) :
    eval K e (subject q) f x g =
      e .vz (fun y => eval K v q y (fun h => g (h f x))) := by
  apply congrArg (e .vz)
  funext y
  let u : Assignment A (Scope T) := extend y (extend g (extend x (extend f e)))
  change eval K u (sub empty q) y (fun h => g (h f x)) = _
  rw [eval_const K u q v]

theorem eval_choose (K : Constants A) (v : Assignment A []) (t : Tm [] T)
    (h : Val A (Ask T)) : eval K v (choose t) h = h (eval K v t) :=
  congrArg h (eval_const K (extend h v) t v)

theorem subject_success (q : Tm [] (Reader T C)) (σ : Sub [Subject T] []) :
    Solves (once q) σ → eval dark nil (σ .vz) (ask q) = some 2 := by
  intro h
  have a : eval dark nil (sub σ (subject q)) Powers.up (some 0) id = some 2 :=
    congrArg (fun w : Model Pack.Result => w Powers.up (some 0) id) (h.semantic dark nil)
  erw [eval_sub,eval_subject dark _ _ nil] at a
  exact a

theorem choose_wins (q : Tm [] (Reader T C)) (t : Tm [] T)
    (h : ask q (eval dark nil t) = some 2) :
    Solves (once q) (push (choose t) empty) := by
  have v : Conv (.app Pack.readout (.app q t)) Pack.answer2 := (Pack.test _).mpr h
  refine Conv.trans ?_ v
  change Conv (sub (push (choose t) empty) (subject q)) _
  apply by_eval
  intro e
  funext f x g
  erw [eval_sub,eval_subject rigid _ _ e]
  exact eval_choose rigid e t (fun y => eval rigid e q y (fun h => g (h f x)))

theorem once_iff (q : Tm [] (Reader T C)) :
    Solvable (once q) ↔ ∃ t : Tm [] T, ask q (eval dark nil t) = some 2 := by
  constructor
  · rintro ⟨σ,h⟩
    exact extract q _ (subject_success q σ h)
  · rintro ⟨t,h⟩
    exact ⟨_,choose_wins q t h⟩

end Matching.Adversary.Origin

/-! The unknown occurs once in the literal syntax and once in
    the canonical long form. Its argument lives in the smaller context
    consisting of only the three target binders. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}
open Arena.Code Exposure

abbrev Params := [o ⇒ Ans,o,U]

def insertZ (T : Ty) : Ren Params [o ⇒ Ans,o,U,Subject T] :=
  rlift (rlift (rlift shift))

def sole (v : Tm Params (Ask T)) : Tm [Subject T] Pack.Result :=
  .lam (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (ren (insertZ T) v))))

def argument (q : Tm [] (Reader T C)) : Tm Params (Ask T) :=
  .lam (.app (.app (sub empty q) (.var .vz))
    (.lam (.app (.var (.vs (.vs .vz))) (.app
      (.app (.var .vz) (.var (.vs (.vs (.vs (.vs .vz))))))
        (.var (.vs (.vs (.vs .vz))))))))

theorem closed_rename (t : Tm [] a) (ρ : Ren Γ Δ) :
    ren ρ (sub empty t) = sub empty t := by
  rw [ren_sub]
  congr 1
  funext _ i
  cases i

theorem syntactic (q : Tm [] (Reader T C)) : subject q = sole (argument q) := by
  unfold subject sole argument
  simp only [ren,closed_rename]
  rfl

theorem sole_long (v : Tm Params (Ask T)) (h : Long v) : Long (sole v) :=
  .lam (.lam (.lam (.base (.app (.var _) ((Exposure.rename v (insertZ T)).2.2.1 h)))))

theorem normal_sole (v : Tm Params (Ask T)) :
    normal (sole v) = sole (normal v) := by
  have h : Conv (sole v) (sole (normal v)) :=
    .lam (.lam (.lam (.app (.refl _) ((Exposure.correct v).1.rename (insertZ T)))))
  exact (Exposure.same h).trans (Exposure.fixed (sole_long _ (Exposure.correct v).2))

theorem long_syntax (q : Tm [] (Reader T C)) :
    normal (subject q) = sole (normal (argument q)) := by
  rw [syntactic,normal_sole]

theorem bare_argument (q : Tm [] (Reader T C)) (u : Bare q) (t : Two T) :
    Bare (argument q) :=
  ⟨t,⟨bare_sub u (fun i => nomatch i),True.intro⟩,two_C,True.intro,
    ⟨True.intro,True.intro⟩,True.intro⟩

theorem bare_sole {v : Tm Params (Ask T)} (h : Bare v) : Bare (sole v) :=
  ⟨two_U,two_o,⟨two_o,two_ans⟩,True.intro,bare_ren h _⟩

theorem pure_once (q : Tm [] (Reader T C)) (u : Bare q) (t : Two T) :
    PureInput (once q) := by
  have a : ContextTwo [Subject T] := by
    intro _ i
    cases i with
    | vz => exact ⟨⟨t,two_ans⟩,two_ans⟩
    | vs i => cases i
  have l : Bare (subject q) := by
    rw [syntactic]
    exact bare_sole (bare_argument q u t)
  refine ⟨?_,a,Pack.two_result,all_two l a,all_two Pack.bare_answer2 empty_two⟩
  change symbols (subject q) ++ symbols Pack.answer2 = []
  rw [no_symbol l,no_symbol Pack.bare_answer2]
  rfl

end Matching.Adversary.Origin

/-! A constant-free equation with one syntactic head occurrence,
    before and after long normalization. The result type and target
    are fixed independently of the queue controller. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}
open Arena.Code Probe Arena.Paths

def Strict (P : Problem) :=
  PureInput P ∧ P.result.order = 3 ∧ ∃ (T : Ty) (v : Tm Params (Ask T)),
    T.order = 8 ∧ (Subject T).order = 10 ∧
    P = ⟨[Subject T],Pack.Result,sole v,Pack.answer2⟩ ∧
    HEq (Exposure.normal P.lhs) (sole (Exposure.normal v))

theorem strict_once (q : Tm [] (Reader T C)) (u : Bare q) (t : Two T)
    (h : T.order = 8) : Strict (once q) := by
  have a : (Subject T).order = 10 := by
    change max (max (T.order + 1) 1 + 1) 1 = 10
    rw [h]
    decide
  refine ⟨pure_once q u t,rfl,T,argument q,h,a,?_,heq_of_eq (long_syntax q)⟩
  unfold once
  rw [syntactic]

def packet (B : Board (Fin n)) (P : Palette (Fin n)) :
    Tm [] (Reader (Unknown n) C) := .lam (Pack.collect B P (Pack.script B P))

theorem packed_arg (B : Board (Fin n)) (P : Palette (Fin n)) (t : Tm [] (Unknown n)) :
    ask (packet B P) (eval dark nil t) = some 2 ↔
      Solves (Pack.packed B P) (push t empty) := by
  rw [Pack.packed_test]
  have h : @extend [] (Unknown n) Counts (eval dark nil t) nil =
      (fun {a} (i : Var [Unknown n] a) => eval dark nil (push t empty i)) := by
    funext _ i
    cases i with
    | vz => rfl
    | vs i => cases i
  rw [← h]
  rfl

theorem singleton_sub (σ : Sub [a] []) : @push [] [] a (σ .vz) empty = @σ := by
  funext _ i
  cases i with
  | vz => rfl
  | vs i => cases i

theorem once_packed (B : Board (Fin n)) (P : Palette (Fin n)) :
    Solvable (once (packet B P)) ↔ Solvable (Pack.packed B P) := by
  rw [once_iff]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,(packed_arg B P t).mp h⟩
  · rintro ⟨σ,h⟩
    refine ⟨σ .vz,(packed_arg _ _ _).mpr ?_⟩
    exact (singleton_sub σ).symm ▸ h

theorem bare_of_all {t : Tm Γ a} (u : AllTwo t) : Bare t := by
  induction t with
  | var => exact True.intro
  | con => exact u.elim
  | app _ _ l r => exact ⟨l u.2.1,r u.2.2⟩
  | lam _ h => exact ⟨u.1.1,h u.2⟩

theorem pure_choose (B : Board (Fin n)) (P : Palette (Fin n))
    (h : PureSolvable (Pack.packed B P)) : PureSolvable (once (packet B P)) := by
  obtain ⟨σ,s,k⟩ := h
  let t := σ .vz
  have q : Solves (Pack.packed B P) (push t empty) := (singleton_sub σ).symm ▸ s
  refine ⟨_,choose_wins _ _ ((packed_arg B P t).mpr q),?_⟩
  have b : Bare t := by
    exact bare_of_all (k .vz).1
  have z : Bare (choose t) := ⟨⟨two_unknown n,two_ans⟩,True.intro,bare_sub b (fun i => nomatch i)⟩
  intro _ i
  change Var [Subject (Unknown n)] _ at i
  cases i with
  | vz => exact ⟨all_two z empty_two,no_symbol z⟩
  | vs i => cases i

def single (M : Queue.Machine n) := once (packet (board M) (canonical (n+6)))

theorem single_shape (M : Queue.Machine n) : Strict (single M) :=
  strict_once (packet (board M) (canonical (n+6))) ⟨two_unknown _,Pack.bare_collect _ _ _⟩ (two_unknown _) (unknown_order _)

theorem single_reduction (M : Queue.Machine n) :
    Queue.acceptsQueue M ↔ Solvable (single M) :=
  (Pack.fixed_reduction M).trans (once_packed _ _).symm

theorem pure_single (M : Queue.Machine n) :
    Queue.acceptsQueue M ↔ PureSolvable (single M) :=
  ⟨fun h => pure_choose _ _ ((Pack.pure_fixed M).mp h),
   fun h => (single_reduction M).mpr (pure_implies h)⟩

end Matching.Adversary.Origin
