import ScanLimitAccess

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}

def stable (w domain act predicate : Data) :=
  every (maps w w) fun r => !(yesAt act r) ||
    every (maps w domain) fun x => !(yesAt predicate x) || yesAt predicate (pull w x r)

def legal (w dom act base : Data) :=
  yesAt act (build w id) && (stable w w act act && stable w dom act base)

theorem impl (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> simp

theorem stable_tag (w : Tab A) (t : Tab B) (v : (A → A) → Bool) (p : (A → B) → Bool) :
    stable w.tag t.tag ((w.fn w).fn flags |>.enc v) ((w.fn t).fn flags |>.enc p) = true ↔
      ∀ r, v r = true → ∀ x, p x = true → p (fun j => x (r j)) = true := by
  simp only [stable,maps_tag,every_tag,impl,pull_tag,yes_fn]

def mark (w : Tab (Point k)) (s : Seed C k) := ((w.fn w).fn flags).enc s.act
def link (w : Tab (Point k)) (c : Tab C) (s : Seed C k) := ((w.fn c).fn flags).enc s.base

theorem legal_tag (w : Tab (Point k)) (c : Tab C) (s : Seed C k) :
    legal w.tag c.tag (mark w s) (link w c s) = true ↔ OK s := by
  rw [legal,mark,link,Bool.and_eq_true,Bool.and_eq_true,stable_tag,stable_tag]
  have eq : build w.tag id = (w.fn w).enc id := build_fn _ _ _ _ fun _ => rfl
  rw [eq,yes_fn,OK]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h r u x y => h u y r x,fun h r x u y => h u r y x⟩

theorem eff_stable {w d r p : X → Data} (a : Effective i id w) (b : Effective i id d)
    (c : Effective i id r) (e : Effective i id p) :
    Effective i Data.bit (fun x => stable (w x) (d x) (r x) (p x)) := by
  unfold stable
  apply eff_every (maps_eff a a)
  apply eff_or (eff_not (eff_yes (eff_old c) (eff_new _)))
  apply eff_every (eff_old (maps_eff a b))
  exact eff_or (eff_not (eff_yes (eff_old (eff_old e)) (eff_new _)))
    (eff_yes (eff_old (eff_old e)) (eff_pull (eff_old (eff_old a)) (eff_new _)
      (eff_old (eff_new _))))

theorem eff_legal {w d r p : X → Data} (a : Effective i id w) (b : Effective i id d)
    (c : Effective i id r) (e : Effective i id p) :
    Effective i Data.bit (fun x => legal (w x) (d x) (r x) (p x)) :=
  eff_and (eff_yes c (eff_build (v := fun _ j => j) a (eff_new _)))
    (eff_and (eff_stable a a c c) (eff_stable a b c e))

end Matching.Scan.Limit
