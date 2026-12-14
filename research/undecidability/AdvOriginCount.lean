import AdvOriginOnce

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
