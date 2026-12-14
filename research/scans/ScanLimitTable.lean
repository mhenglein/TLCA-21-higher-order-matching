import Computability.Printing

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
variable {A B X : Type} {i : X → Data}

abbrev bag := Data.list (id : Data → Data)

def items : Data → List Data
  | .nil => []
  | .pair d ds => d :: items ds

theorem items_list (f : A → Data) (xs : List A) : items (Data.list f xs) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

theorem items_bag (xs : List Data) : items (bag xs) = xs := by
  rw [items_list,List.map_id]

theorem bag_items (x : Data) : bag (items x) = x := by
  induction x with
  | nil => rfl
  | pair a b _ ih => exact congrArg (Data.pair a) ih

structure Tab (A : Type) where
  enc : A → Data
  inj : ∀ {a b}, enc a = enc b → a = b
  rows : List A
  full : ∀ a, a ∈ rows
  default : A

def Tab.tag (t : Tab A) : Data := Data.list t.enc t.rows

def graph (t : Tab A) (f : A → Data) := Data.list (fun x => Data.pair (t.enc x) (f x)) t.rows

def get (m k : Data) : Data :=
  (items m).foldr (fun v z => if v.left = k then v.right else z) .nil

theorem read_graph (t : Tab A) (f : A → Data) (x : A) :
    get (graph t f) (t.enc x) = f x := by
  suffices ∀ xs : List A, x ∈ xs →
      get (Data.list (fun z => Data.pair (t.enc z) (f z)) xs) (t.enc x) = f x from
    this _ (t.full x)
  intro xs h
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    by_cases e : t.enc a = t.enc x
    · cases t.inj e
      simp [get,Data.list,items,Data.left,Data.right]
    · simpa [get,Data.list,items,Data.left,Data.right,e] using ih
        ((List.mem_cons.mp h).resolve_left (fun v => e (congrArg t.enc v.symm)))

end Matching.Scan.Limit
