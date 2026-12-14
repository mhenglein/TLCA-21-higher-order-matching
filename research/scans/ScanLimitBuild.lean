import ScanLimitArrow

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}

variable {w act t u f r x : X → Data}

theorem eff_call (hw : Effective i id w) (hf : Effective i id f)
    (hr : Effective i id r) (hx : Effective i id x) :
    Effective i id (fun j => call (w j) (f j) (r j) (x j)) := by
  unfold call
  apply eff_build hw
  exact eff_get (eff_get (eff_old hf) (eff_get (eff_old hr) (eff_new _)))
    (eff_get (eff_old hx) (eff_new _))

theorem eff_action (hw : Effective i id w) (ha : Effective i id act)
    (ht : Effective i id t) (hu : Effective i id u) (hf : Effective i id f) :
    Effective i Data.bit (fun j => action (w j) (act j) (t j) (u j) (f j)) := by
  unfold action
  apply eff_every (maps_eff hw hw)
  apply eff_or (eff_not (eff_yes (eff_old ha) (eff_new _)))
  apply eff_every (eff_old (maps_eff hw (eff_left ht)))
  exact eff_or (eff_not (eff_yes (eff_old (eff_old (eff_right ht))) (eff_new _)))
    (eff_yes (eff_old (eff_old (eff_right hu)))
      (eff_call (eff_old (eff_old hw)) (eff_old (eff_old hf)) (eff_old (eff_new _)) (eff_new _)))

theorem eff_arrow (hw : Effective i id w) (ha : Effective i id act)
    (ht : Effective i id t) (hu : Effective i id u) :
    Effective i id (fun j => arrow (w j) (act j) (t j) (u j)) := by
  have fs := maps_eff (eff_left ht) (eff_left hu)
  unfold arrow
  apply eff_pair fs
  apply eff_build (maps_eff hw fs)
  exact eff_bit (eff_action (eff_old hw) (eff_old ha) (eff_old ht) (eff_old hu) (eff_new _))

def lift (w dom act base : Data) : Ty → Data
  | .atom _ => .pair dom base
  | .arr a b => arrow w act (lift w dom act base a) (lift w dom act base b)

theorem lift_tag (w : Tab (Point k)) (c : Tab C) (s : Seed C k) (a : Ty) :
    Describes w c s a (lift w.tag c.tag (mark w s) (link w c s) a) := by
  induction a with
  | atom i => exact ⟨rfl,fun x => iff_of_eq (congrArg (· = true) (yes_fn (w.fn c) s.base x))⟩
  | arr _ _ l r => exact arrow_tag l r

theorem eff_lift (a : Ty) (hw : Effective i id w) (hd : Effective i id t)
    (ha : Effective i id act) (hb : Effective i id u) :
    Effective i id (fun j => lift (w j) (t j) (act j) (u j) a) := by
  induction a with
  | atom => exact eff_pair hd hb
  | arr _ _ l r => exact eff_arrow hw ha l r

end Matching.Scan.Limit
