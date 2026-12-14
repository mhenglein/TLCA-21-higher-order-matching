import ScanLimitMapRows
import ScanLimitData

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)

namespace MapRows

abbrev duo := pairCode (id : Data → Data) (id : Data → Data)

theorem seed_eff : Effective duo id (fun p => seed p.1 p.2) := by
  have action := eff_pair (eff_snd id id) (eff_fst id id)
  have e := eff_map (op := fun y x => Data.pair x y) id id id
    action (eff_items (eff_fst id id)) (eff_snd id id)
  exact eff_bag e

theorem entry_eff : Effective (pairCode duo id) id
    (fun p => Data.pair p.2.left (if p.2.left = p.1.1 then p.1.2 else p.2.right)) := by
  have xy := eff_fst duo id
  have v := eff_snd duo id
  have lit := eff_left v
  have cond := eff_cond (eff_eq lit (eff_first xy)) (eff_second xy) (eff_right v)
  apply eff_congr (eff_pair lit cond)
  intro p
  simp only [decide_eq_true_eq]

theorem adjust_eff : Effective (pairCode duo id) id
    (fun p => adjust p.1.1 p.1.2 p.2) := by
  have xf := eff_fst duo id
  have keys := eff_prod (eff_first xf) (eff_snd duo id)
  have e := eff_map (op := fun (p : Data × Data) (v : Data) =>
    Data.pair v.left (if v.left = p.1 then p.2 else v.right))
    duo id id entry_eff (eff_items (eff_second xf)) keys
  exact eff_bag e

theorem layer_eff : Effective (pairCode bag (pairCode bag id)) bag
    (fun p => layer p.1 p.2.2 p.2.1) := by
  let env := pairCode bag id
  have bx := eff_fst env id
  have step := eff_map (op := fun (xf : Data × Data) => adjust xf.1 xf.2)
    duo id id adjust_eff (eff_first bx) (eff_prod (eff_second bx) (eff_snd env id))
  have root := eff_snd bag (pairCode bag id)
  have e := eff_flatMap (op := fun (bx : List Data × Data) f => bx.1.map (adjust bx.2 f))
    env id id step (eff_first root) (eff_prod (eff_fst bag (pairCode bag id)) (eff_second root))
  exact e

end MapRows

theorem maps_eff {X : Type} {i : X → Data} {a b : X → Data}
    (ha : Effective i id a) (hb : Effective i id b) :
    Effective i id (fun x => maps (a x) (b x)) := by
  have bs := eff_items hb
  have start := eff_map (op := MapRows.seed) id id id MapRows.seed_eff bs ha
  have loop := eff_foldr (op := MapRows.layer) bag id bag MapRows.layer_eff
    (eff_items ha) start bs
  exact eff_bag loop

end Matching.Scan.Limit
