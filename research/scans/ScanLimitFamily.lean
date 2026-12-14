import ScanLimitBuild

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}

open HOM (tail unknown)
open TypedSpines (arrows)

/-- Iterate the arrow operation once per allocator. No bound on the
arity of the unknown is baked into the finite program. -/
def iter (w act t u : Data) (n : Nat) :=
  (List.replicate n ()).foldr (fun _ => arrow w act t) u

def family (w dom act base : Data) (n : Nat) :=
  let atType := lift w dom act base
  arrow w act (atType (mono HOM.D))
    (iter w act (atType (mono HOM.A)) (atType (mono HOM.R ⇒ O)) n)

theorem iter_tag {L : Type} (w : Tab (Point k)) (c : Tab C) (s : Seed C k) (ls : List L) :
    let atType := lift w.tag c.tag (mark w s) (link w c s)
    Describes w c s (mono (arrows (tail ls)))
      (iter w.tag (mark w s) (atType (mono HOM.A)) (atType (mono HOM.R ⇒ O)) ls.length) := by
  induction ls with
  | nil => exact lift_tag w c s (mono HOM.R ⇒ O)
  | cons x xs ih =>
    simp only [iter,List.length_cons,List.replicate_succ,List.foldr_cons]
    exact arrow_tag (lift_tag w c s (mono HOM.A)) ih

theorem family_tag {L : Type} (w : Tab (Point k)) (c : Tab C) (s : Seed C k) (ls : List L) :
    Describes w c s (mono (unknown ls))
      (family w.tag c.tag (mark w s) (link w c s) ls.length) :=
  arrow_tag (lift_tag w c s (mono HOM.D)) (iter_tag w c s ls)

variable {w act t u : X → Data} {n : X → Nat}

theorem eff_iter (hw : Effective i id w) (ha : Effective i id act)
    (ht : Effective i id t) (hu : Effective i id u) (hn : Effective i Data.nat n) :
    Effective i id (fun x => iter (w x) (act x) (t x) (u x) (n x)) := by
  have s := eff_fst i (pairCode id unitCode)
  have step := eff_arrow (eff_comp s hw) (eff_comp s ha) (eff_comp s ht)
    (eff_first (eff_snd i (pairCode id unitCode)))
  exact eff_foldr (op := fun x _ => arrow (w x) (act x) (t x))
    i unitCode id step (eff_unary hn) hu (eff_id _)

theorem eff_family (hw : Effective i id w) (hd : Effective i id t)
    (ha : Effective i id act) (hb : Effective i id u) (hn : Effective i Data.nat n) :
    Effective i id (fun x => family (w x) (t x) (act x) (u x) (n x)) := by
  have h := fun a => eff_lift a hw hd ha hb
  exact eff_arrow hw ha (h (mono HOM.D)) (eff_iter hw ha
    (h (mono HOM.A)) (h (mono HOM.R ⇒ O)) hn)

end Matching.Scan.Limit
