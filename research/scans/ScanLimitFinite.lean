import ScanLimitFit
import ScanLimitSize

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
open TypedSpines (arrows)
variable {g ts : List GT}

/-- Universal check for a single nonempty finite carrier and a
single nonempty set of positions. Relations and monoids are enumerated. -/
def examine (p : Input) (w dom : Data) :=
  every (maps (maps w w) flags.tag) fun act =>
    every (maps (maps w dom) flags.tag) fun base => passes p w dom act base

theorem examine_tag (p : Input) (w : Tab (Point k)) (c : Tab C) :
    examine p w.tag c.tag = true ↔
      ∀ (s : Seed C k) (u : Constants (Flat C)), OK s → InModel (reduce p) s u := by
  simp only [examine,maps_tag,every_tag]
  constructor
  · exact fun h s u ok => (pass_tag p w c s).mp (h s.act s.base) ok u
  · exact fun h f g => (pass_tag p w c ⟨f,g⟩).mpr fun ok u => h _ u ok

def test (p : Input) (n k : Nat) := examine p (sizeTag k) (sizeTag n)

theorem captures (p : Input) : Full (reduce p) ↔ ∀ n k, test p n k = true := by
  constructor
  · intro h n k
    rw [test,point_tag,point_tag,examine_tag]
    exact h _ ⟨point n⟩ k
  · intro h C fin k
    obtain ⟨n,c,z⟩ := sized fin
    have y := h n k
    rw [test,z,point_tag,examine_tag] at y
    exact y

end Matching.Scan.Limit
