import AdvOriginCount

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
