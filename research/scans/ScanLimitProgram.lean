import ScanLimitFinite

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
open TypedSpines (arrows)
variable {g ts : List GT}

variable {w dom z step t act base : X → Data} {p : X → Input}

theorem eff_fits (hp : Effective i inputCode p) (hw : Effective i id w)
    (hd : Effective i id dom) (hz : Effective i id z) (hs : Effective i id step)
    (ht : Effective i id t) :
    Effective i Data.bit (fun j => fits (p j) (w j) (dom j) (z j) (step j) (t j)) := by
  unfold fits
  apply eff_found (eff_left ht)
  apply eff_and
  · apply eff_yes (eff_old (eff_right ht))
    apply eff_build (eff_old hw)
    exact eff_old (eff_new _)
  · exact eff_checks (eff_old hp) (eff_old hd) (eff_old hz) (eff_old hs) (eff_new _)

theorem eff_realizable (hp : Effective i inputCode p) (hw : Effective i id w)
    (hd : Effective i id dom) (ht : Effective i id t) :
    Effective i Data.bit (fun j => realizable (p j) (w j) (dom j) (t j)) := by
  unfold realizable
  apply eff_every hd
  apply eff_every (eff_old (maps_eff hd hd))
  exact eff_fits (eff_old (eff_old hp)) (eff_old (eff_old hw)) (eff_old (eff_old hd))
    (eff_old (eff_new _)) (eff_new _) (eff_old (eff_old ht))

theorem eff_passes (hp : Effective i inputCode p) (hw : Effective i id w)
    (hd : Effective i id dom) (ha : Effective i id act) (hb : Effective i id base) :
    Effective i Data.bit (fun j => passes (p j) (w j) (dom j) (act j) (base j)) := by
  have len := eff_length (eff_comp hp Alphabet.eff_marks)
  have hn : Effective i Data.nat (fun x => (HOM.PCP.alphabet (p x)).length) :=
    eff_congr len fun x => by rw [← Alphabet.marks_eq,List.length_map]
  exact eff_or (eff_not (eff_legal hw hd ha hb))
    (eff_realizable hp hw hd (eff_family hw hd ha hb hn))

theorem eff_examine (hp : Effective i inputCode p) (hw : Effective i id w)
    (hd : Effective i id dom) :
    Effective i Data.bit (fun j => examine (p j) (w j) (dom j)) := by
  unfold examine
  apply eff_every (maps_eff (maps_eff hw hw) (eff_const _ id flags.tag))
  apply eff_every (eff_old (maps_eff (maps_eff hw hd) (eff_const _ id flags.tag)))
  exact eff_passes (eff_old (eff_old hp)) (eff_old (eff_old hw)) (eff_old (eff_old hd))
    (eff_old (eff_new _)) (eff_new _)

theorem eff_test : Effective (pairCode inputCode (pairCode Data.nat Data.nat)) Data.bit
    (fun z => test z.1 z.2.1 z.2.2) := by
  have x := eff_snd inputCode (pairCode Data.nat Data.nat)
  exact eff_examine (eff_fst _ _) (eff_sizeTag (eff_second x)) (eff_sizeTag (eff_first x))

end Matching.Scan.Limit
