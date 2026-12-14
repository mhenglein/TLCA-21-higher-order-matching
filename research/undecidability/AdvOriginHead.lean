import AdvOriginSingle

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
