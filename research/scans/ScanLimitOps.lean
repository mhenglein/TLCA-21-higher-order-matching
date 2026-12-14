import ScanLimitData
import ScanLimitMapRows

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
variable {A B X : Type} {i : X → Data} {f : X → Data}

def every (a : Data) (p : Data → Bool) := (items a).all p
def found (a : Data) (p : Data → Bool) := (items a).any p
def build (a : Data) (v : Data → Data) := bag ((items a).map fun x => Data.pair x (v x))

theorem every_tag (a : Tab A) (p : Data → Bool) :
    every a.tag p = true ↔ ∀ x, p (a.enc x) = true := by
  rw [every,Tab.tag,items_list,List.all_eq_true]
  constructor
  · exact fun h x => h _ (List.mem_map.mpr ⟨x,a.full x,rfl⟩)
  · rintro h y m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact h x

theorem found_tag (a : Tab A) (p : Data → Bool) :
    found a.tag p = true ↔ ∃ x, p (a.enc x) = true := by
  rw [found,Tab.tag,items_list,List.any_eq_true]
  constructor
  · rintro ⟨y,m,h⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact ⟨x,h⟩
  · rintro ⟨x,h⟩
    exact ⟨_,List.mem_map.mpr ⟨x,a.full x,rfl⟩,h⟩

theorem build_tag (t : Tab A) (v : Data → Data) :
    build t.tag v = graph t (fun x => v (t.enc x)) := by
  rw [build,Tab.tag,items_list,List.map_map,MapRows.pack]; rfl

theorem eff_build {v : X → Data → Data} (h : Effective i id f)
    (t : Effective (pairCode i id) id (fun p => v p.1 p.2)) :
    Effective i id (fun x => build (f x) (v x)) :=
  eff_bag (eff_map (op := fun x d => Data.pair d (v x d)) i id id
    (eff_pair (eff_snd i id) t) (eff_items h) (eff_id i))

theorem eff_every {v : X → Data → Bool} (h : Effective i id f)
    (t : Effective (pairCode i id) Data.bit (fun p => v p.1 p.2)) :
    Effective i Data.bit (fun x => every (f x) (v x)) := by
  have u := eff_snd i (pairCode Data.bit id)
  have step := eff_and (eff_comp (eff_prod (eff_fst i _) (eff_second u)) t) (eff_first u)
  apply eff_congr (eff_foldr (op := fun x d b => v x d && b) i id Data.bit step
    (eff_items h) (eff_const _ _ true) (eff_id i))
  intro x
  unfold every
  induction items (f x) with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons,List.all_cons,ih]; rfl

theorem eff_found {v : X → Data → Bool} (h : Effective i id f)
    (t : Effective (pairCode i id) Data.bit (fun p => v p.1 p.2)) :
    Effective i Data.bit (fun x => found (f x) (v x)) := by
  apply eff_congr (eff_not (eff_every (v := fun x d => !(v x d)) h (eff_not t)))
  intro x
  unfold found every
  induction items (f x) with
  | nil => rfl
  | cons _ _ ih => rw [List.all_cons,List.any_cons,Bool.not_and,ih,Bool.not_not]

end Matching.Scan.Limit
