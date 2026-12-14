import ScanLimitMapTab

namespace Matching.Scan.Limit

open HOM.Computability
variable {A B : Type}

namespace MapRows

def seed (a y : Data) : Data :=
  bag ((items a).map (fun x => .pair x y))

/-- Rewrite every occurrence of the key, preserving repeated rows. -/
def adjust (x f y : Data) : Data :=
  bag ((items f).map (fun v => .pair v.left (if v.left = x then y else v.right)))

def layer (bs : List Data) (x : Data) (fs : List Data) :=
  fs.flatMap (fun f => bs.map (adjust x f))

def enumerate (a : Data) (bs xs : List Data) :=
  xs.foldr (layer bs) (bs.map (seed a))

theorem pack (f : A → Data) (xs : List A) : bag (xs.map f) = Data.list f xs := by
  rw [← items_list,bag_items]

theorem seed_tag (a : Tab A) (b : Tab B) (y : B) :
    seed a.tag (b.enc y) = (a.fn b).enc (fun _ => y) := by
  unfold seed
  rw [Tab.tag,items_list,List.map_map,pack]
  rfl

theorem adjust_tag (a : Tab A) (b : Tab B) (x : A) (f : A → B) (y : B) :
    adjust (a.enc x) ((a.fn b).enc f) (b.enc y) = (a.fn b).enc (a.set x f y) := by
  change adjust (a.enc x) (graph a (fun z => b.enc (f z))) (b.enc y) =
    graph a (fun z => b.enc (a.set x f y z))
  unfold adjust graph
  rw [items_list,List.map_map,pack]
  simp only [Function.comp_def,Data.left,Data.right,Tab.set,apply_ite b.enc]
  rfl

theorem enumerate_tag (a : Tab A) (b : Tab B) (xs : List A) :
    enumerate a.tag (items b.tag) (xs.map a.enc) = (a.fill b xs).map (a.fn b).enc := by
  have hb : items b.tag = b.rows.map b.enc := items_list _ _
  induction xs with
  | nil =>
    change (items b.tag).map (seed a.tag) =
      (b.rows.map (fun y _ => y)).map (a.fn b).enc
    simp only [hb,List.map_map,Function.comp_def,seed_tag]
  | cons x xs ih =>
    change layer (items b.tag) (a.enc x) (enumerate a.tag (items b.tag) (xs.map a.enc)) =
      (a.extend b x (a.fill b xs)).map (a.fn b).enc
    rw [ih]
    simp only [layer,Tab.extend,List.map_flatMap,List.flatMap_map,hb,List.map_map,
      Function.comp_def,adjust_tag]

end MapRows

def maps (a b : Data) : Data := bag (MapRows.enumerate a (items b) (items a))

theorem maps_tag (a : Tab A) (b : Tab B) : maps a.tag b.tag = (a.fn b).tag := by
  have ha : items a.tag = a.rows.map a.enc := items_list _ _
  rw [maps,ha,MapRows.enumerate_tag,MapRows.pack]
  rfl

end Matching.Scan.Limit
