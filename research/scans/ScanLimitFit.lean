import ScanLimitFamily
import ScanLimitRows

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
open TypedSpines (arrows)
variable {g ts : List GT}

def fits (p : Input) (w dom z step bundle : Data) :=
  found bundle.left fun v => yesAt bundle.right (build w (fun _ => v)) &&
    checks p dom z step v

theorem fits_tag (p : Input) {w : Tab (Point k)} {c : Tab C} {s : Seed C k}
    (u : Constants (Flat C)) {t : Data} (h : Describes w c s (Kind (reduce p)) t) :
    fits p w.tag c.tag (c.enc (u O 0)) ((c.fn c).enc (u D 1)) t = true ↔
      InModel (reduce p) s u := by
  rw [fits,h.1,found_tag,InModel]
  apply exists_congr
  intro v
  have b : build w.tag (fun _ => (c.atTy (Kind (reduce p))).enc v) =
      (w.fn (c.atTy (Kind (reduce p)))).enc (fun _ => v) := build_fn _ _ _ _ fun _ => rfl
  erw [Bool.and_eq_true,b,h.2,checks_tag p c u v]

def realizable (p : Input) (w dom t : Data) :=
  every dom fun z => every (maps dom dom) fun step => fits p w dom z step t

def defaultValue (z : C) : (a : Ty) → V C a
  | .atom _ => z
  | .arr _ b => fun _ => defaultValue z b

def model (z : C) (f : C → C) : Constants (Flat C) := fun a _ =>
  if h : a = D then h.symm ▸ (f : V C D) else defaultValue z a

theorem all_values (p : Input) {w : Tab (Point k)} {c : Tab C} {s : Seed C k}
    {t : Data} (h : Describes w c s (Kind (reduce p)) t) :
    realizable p w.tag c.tag t = true ↔ ∀ u, InModel (reduce p) s u := by
  rw [realizable,maps_tag,every_tag]
  simp only [every_tag]
  constructor
  · exact fun e u => (fits_tag p u h).mp (e (u O 0) (u D 1))
  · exact fun e z f => (fits_tag p (model z f) h).mpr (e _)

def passes (p : Input) (w dom act base : Data) :=
  !(legal w dom act base) || realizable p w dom
    (family w dom act base (HOM.PCP.alphabet p).length)

theorem pass_tag (p : Input) (w : Tab (Point k)) (c : Tab C) (s : Seed C k) :
    passes p w.tag c.tag (mark w s) (link w c s) = true ↔
      (OK s → ∀ u, InModel (reduce p) s u) := by
  have h : Describes w c s (Kind (reduce p)) _ := family_tag w c s (HOM.PCP.alphabet p)
  rw [passes,impl,legal_tag,all_values p h]

end Matching.Scan.Limit
