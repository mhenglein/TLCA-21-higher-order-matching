import AdvRows

/-! A false positive when one slot accepts a function as an argument.
The challenge and all probes are in the same beta-eta matching problem
language. Quantify over arbitrary cases for the fresh ground name. -/
namespace Matching.Adversary.Reentry

abbrev o := O 0
abbrev H := o ⇒ (o ⇒ o) ⇒ o

def a : Tm Γ o := .con 2
def b : Tm Γ o := .con 3
def ident : Tm Γ (o ⇒ o) := .lam (.var .vz)

def pair (z : Tm Γ H) (x : Tm Γ o) (k : Tm Γ (o ⇒ o)) : Tm Γ o :=
  .app (.app z x) k

def first : Tm Γ H := .lam (.lam (.var (.vs .vz)))
def second (y : Tm Γ o) : Tm Γ H := .lam (.lam
  (.app (.var .vz) (ren shift (ren shift y))))
def stop (y : Tm Γ o) : Tm Γ H := .lam (.lam (ren shift (ren shift y)))

/-- D x k = k x. This input feeds an argument to its sibling. -/
def D : Tm [] H := .lam (.lam (.app (.var .vz) (.var (.vs .vz))))

def ask (z : Tm Γ H) (t : Tm Γ o) : Row [H] 0 := ⟨push z empty,t⟩
def challenge : Row [H] 0 :=
  ⟨vars,pair (.var .vz) a ident⟩
def ordinary := ask D b

def tests : List (Row [H] 0) :=
  [ask (first : Tm [] H) a,ask (second (.var .vz : Tm [o] o)) (.var .vz),
    ask (stop (.var .vz : Tm [o] o)) (.var .vz),ordinary]

/-- S z = z a (fun _ => z b id). -/
def S : Tm [H] o :=
  pair (.var .vz) a (.lam (pair (.var (.vs .vz)) b ident))

theorem probes (y : Tm Γ o) :
    (ask (first : Tm Γ H) a).pass S ∧
    (ask (second y) y).pass S ∧ (ask (stop y) y).pass S := by
  refine ⟨conv_iff.mpr rfl,?_,?_⟩
  · apply by_eval
    intro e
    simp only [S,ask,second,pair,sub,slift,push,ren,shift,eval,eval_ren,extend,ident]
    rfl
  · apply by_eval
    intro e
    simp only [S,ask,stop,pair,sub,slift,push,ren,shift,eval,eval_ren,extend]
    rfl

theorem yes : HasBody tests := by
  refine ⟨S,?_⟩
  intro q m
  simp [tests] at m
  rcases m with rfl|rfl|rfl|rfl <;> exact conv_iff.mpr rfl

theorem no : ¬ HasBody [challenge,ordinary] := by
  rintro ⟨t,h⟩
  have q : challenge.pass t := h _ List.mem_cons_self
  change Conv (sub vars t) (pair (.var .vz) a ident) at q
  rw [sub_id] at q
  have y := q.subst ordinary.give
  have v := y.symm.trans (h ordinary (List.mem_cons_of_mem _ List.mem_cons_self))
  have c := v.same_nf
  cases c

theorem false_positive :
    Solvable (problem tests) ∧ ¬ Solvable (problem [challenge,ordinary]) :=
  ⟨(packed _).mpr yes,fun h => no ((packed _).mp h)⟩

end Matching.Adversary.Reentry
