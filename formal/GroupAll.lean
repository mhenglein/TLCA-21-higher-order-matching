import GroupLeaf

/-! Simultaneously test every leaf, including every failure, at all
valid queries of one fixed comparison budget. -/
namespace Matching.Group

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {a : Ty} {Γ : Ctx} {d k n : Nat} {h : 2 ≤ d}
  {hk : n ≤ k} {e : CallSource.Env F n Γ} {v : Fin n → F.Value a}

def SameLeaves (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (v w : F.Value a) :=
  ∀ q, Valid F K h a q → ∀ c, Leaf c → (ask F a v q = some c ↔ ask F a w q = some c)

def testsAt (F : Frame) (a : Ty) (n : Nat) :=
  (List.finRange n).flatMap fun i => (queries F a).flatMap fun q => F.pool.map fun c => (i,q,c)

theorem in_pool {u : F.Value a} {q : Query F a} {c : Code} (p : ask F a u q = some c) :
    c ∈ F.pool := by
  induction a with
  | atom i =>
    change F.read u q = some c at p
    unfold Frame.read at p
    split at p
    · obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp p
      exact z.property
    · cases p
  | arr _ _ _ ih => exact ih p

theorem all_tests (fit : 3 ≤ d) (le : d ≤ k) (z : Model F K h e)
    (p : Der K F.interp k (grid F hk e) a v true)
    (lim : (testsAt F a n).length ≤ k) :
    ∃ t : Tm Γ a, Uses K t ∧
      ∀ i, SameLeaves F K h a (v i) (valuesAt F e t i) := by
  classical
  let cond := fun y : Fin n × Query F a × Code => Valid F K h a y.2.1 ∧ Leaf y.2.2
  let b := (testsAt F a n).filter (fun y => decide (cond y))
  have small : b.length ≤ k := Nat.le_trans (List.length_filter_le _ _) lim
  have good (i : Fin b.length) : cond (b.get i) :=
    of_decide_eq_true (List.mem_filter.mp (List.get_mem b i)).2
  obtain ⟨t,u,r⟩ := leaf_tests fit le z p (fun i => (b.get i).1) small
    (fun i => (b.get i).2.1) (fun i => (b.get i).2.2)
    (fun i => (good i).1) (fun i => (good i).2)
  refine ⟨t,u,?_⟩
  intro i q g c l
  by_cases m : c ∈ F.pool
  · have w : (i,q,c) ∈ b := List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
        ⟨q,listed g,List.mem_map.mpr ⟨c,m,rfl⟩⟩⟩,decide_eq_true ⟨g,l⟩⟩
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp w
    have y := r j
    simp only [eq] at y
    exact y
  · exact iff_of_false (fun p => m (in_pool p)) (fun p => m (in_pool p))

theorem closed_tests {v : F.Value a} {one : 1 ≤ k} (fit : 3 ≤ d) (le : d ≤ k)
    (p : Pass K F.interp one a v) (lim : (testsAt F a 1).length ≤ k) :
    ∃ t : Tm [] a, Uses K t ∧ SameLeaves F K h a v (F.denote t) := by
  have y : Der K F.interp k (grid F one (CallSource.initial F 1)) a (fun _ => v) true :=
    reindex (z := grid F one (CallSource.initial F 1)) p id (fun w => False.elim w)
  obtain ⟨t,u,g⟩ := all_tests (h := h) (e := CallSource.initial F 1) (v := fun _ => v)
    (hk := one) fit le (fun _ {_} j => nomatch j) y lim
  exact ⟨t,u,g 0⟩

end Matching.Group
