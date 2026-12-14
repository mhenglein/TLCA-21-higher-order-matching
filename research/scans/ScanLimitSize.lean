import ScanLimitSeed

namespace Matching.Scan.Limit

open HOM.Computability

/-- A world indexed by n has n + 1 points. -/
def sizeTag (n : Nat) := Data.list Data.nat (List.range (n+1))

def point (n : Nat) : Tab (OneWorld.Point n) where
  enc j := Data.nat j.val
  inj h := Fin.ext (Data.nat_injective h)
  rows := List.finRange (n+1)
  full := List.mem_finRange
  default := 0

theorem point_tag (n : Nat) : sizeTag n = (point n).tag := by
  rw [← bag_items (sizeTag n),← bag_items (point n).tag]
  apply congrArg bag
  rw [sizeTag,Tab.tag,items_list,items_list]
  apply List.ext_getElem <;> simp [point]

/-- Retain the carrier and give its elements consecutive codes in
order of first appearance, even when the original table repeats rows. -/
theorem sized {C : Type} (h : Nonempty (Tab C)) :
    ∃ n : Nat, ∃ t : Tab C, sizeTag n = t.tag := by
  obtain ⟨c⟩ := h
  letI : DecidableEq C := fun a b =>
    if e : c.enc a = c.enc b then .isTrue (c.inj e)
    else .isFalse (fun p => e (congrArg c.enc p))
  let xs := c.rows.eraseDups
  have full (x : C) : x ∈ xs := List.mem_eraseDups.mpr (c.full x)
  have distinct : xs.Nodup := HOM.Extraction.distinct_firsts c.rows
  have lt (x : C) : xs.idxOf x < xs.length := List.idxOf_lt_length_of_mem (full x)
  have inj {x y : C} (e : Data.nat (xs.idxOf x) = Data.nat (xs.idxOf y)) : x = y := by
    have eq : (⟨xs.idxOf x,lt x⟩ : Fin xs.length) = ⟨xs.idxOf y,lt y⟩ :=
      Fin.ext (Data.nat_injective e)
    exact (List.getElem_idxOf (lt x)).symm.trans
      ((congrArg xs.get eq).trans (List.getElem_idxOf (lt y)))
  let t : Tab C := ⟨fun x => Data.nat (xs.idxOf x),inj,xs,full,c.default⟩
  refine ⟨xs.length-1,t,?_⟩
  have len : xs.length-1+1 = xs.length := by have := lt c.default; omega
  rw [← bag_items (sizeTag _),← bag_items t.tag]
  apply congrArg bag
  rw [sizeTag,len,Tab.tag,items_list,items_list]
  apply List.ext_getElem <;> simp [t,distinct.idxOf_getElem]

theorem eff_sizeTag {X : Type} {i : X → Data} {f : X → Nat} (h : Effective i Data.nat f) :
    Effective i id (fun x => sizeTag (f x)) :=
  eff_range (eff_succ h)

end Matching.Scan.Limit
