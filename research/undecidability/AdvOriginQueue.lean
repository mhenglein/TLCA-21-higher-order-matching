import AdvOriginHead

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
