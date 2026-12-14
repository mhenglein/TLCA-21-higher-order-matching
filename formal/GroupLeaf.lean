import GroupCover

/-! One term agrees with a whole list of leaf tests simultaneously.
Calls can repeat a given row with different arguments and slots.
Both successes and failures are preserved. -/
namespace Matching.Group

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {a : Ty} {Γ : Ctx} {d k n m : Nat}
  {h : 2 ≤ d} {hk : n ≤ k} {e : CallSource.Env F n Γ}
  {v : Fin n → F.Value a}

def Leaf (c : Code) := ∀ t ∈ c.parts, t = c

theorem possible (fit : 3 ≤ d) (le : d ≤ k) (z : Model F K h e)
    (p : Der K F.interp k (grid F hk e) a v true)
    (q : Fin n → Query F a) (c : Letters n)
    (ok : ∀ i, Valid F K h a (q i)) (l : ∀ i, Leaf (c i))
    (w : ∀ i, ∃ y : F.Value (.atom a.result), Inside F K h (.atom a.result) y ∧
      F.read y (CallCode.slot F a (q i)) = some (c i)) :
    ∃ t : Tm Γ a, Uses K t ∧ ∀ i,
      ask F a (v i) (q i) = some (c i) ↔ ask F a (valuesAt F e t i) (q i) = some (c i) := by
  induction a generalizing Γ with
  | atom j =>
    let P : Arena := ⟨F,K,d,h,fit,j⟩
    let r : Fin n → Obs P := fun i =>
      ⟨q i,c i,l i,⟨Classical.choose (w i),(Classical.choose_spec (w i)).1⟩,
        (Classical.choose_spec (w i)).2⟩
    exact recover (P := P) le hk e z p r
  | arr a b _ ih =>
    obtain ⟨t,u,g⟩ := ih (fun i => model_extend (z i) (ok i).1)
      (open_one p (fun i => (q i).1)) (fun i => (q i).2) (fun i => (ok i).2) w
    exact ⟨.lam t,u,g⟩

theorem leaf_tests (fit : 3 ≤ d) (le : d ≤ k) (z : Model F K h e)
    (p : Der K F.interp k (grid F hk e) a v true)
    (s : Fin m → Fin n) (lim : m ≤ k) (q : Fin m → Query F a) (c : Letters m)
    (ok : ∀ i, Valid F K h a (q i)) (l : ∀ i, Leaf (c i)) :
    ∃ t : Tm Γ a, Uses K t ∧ ∀ i,
      ask F a (v (s i)) (q i) = some (c i) ↔
      ask F a (valuesAt F e t (s i)) (q i) = some (c i) := by
  classical
  let test (i : Fin m) := ∃ y : F.Value (.atom a.result), Inside F K h (.atom a.result) y ∧
    F.read y (CallCode.slot F a (q i)) = some (c i)
  let b := (List.finRange m).filter (fun i => decide (test i))
  have mem (i : Fin m) : i ∈ b ↔ test i := by
    simp [b]
  have small : b.length ≤ k := Nat.le_trans (List.length_filter_le _ _)
    (by simpa using lim)
  let y := CallSource.pull e (fun i => s (b.get i))
  have g : Der K F.interp k (grid F small y) a (fun i => v (s (b.get i))) true := by
    exact reindex (z := grid F small y) p (fun i => s (b.get i))
      (by rintro _ _ ⟨j,rfl⟩; exact ⟨j,rfl⟩)
  obtain ⟨t,u,r⟩ := possible fit le (fun i => z (s (b.get i))) g
    (fun i => q (b.get i)) (fun i => c (b.get i)) (fun i => ok _) (fun i => l _)
    (fun i => (mem _).mp (List.get_mem _ _))
  refine ⟨t,u,fun i => ?_⟩
  by_cases hq : test i
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((mem _).mpr hq)
    exact r j
  · have neg {w : F.Value a} (inside : Inside F K h a w) :
        ask F a w (q i) ≠ some (c i) := by
      intro hit
      exact hq ⟨_,CallHead.inside_result inside (q i) (ok i),by rw [CallHead.at_slot]; exact hit⟩
    exact iff_of_false (neg (inside_at le p (s i)
      (by rintro _ _ ⟨j,rfl⟩; exact z _ j))) (neg (model_eval (z _) u))

theorem services (fit : 3 ≤ d) (le : d ≤ k) (z : Model F K h e)
    (p : Der K F.interp k (grid F hk e) a v true)
    {s : Fin m → Fin n} (lim : m ≤ k) {q : Fin m → Query F a} {c : Letters m}
    (ok : ∀ i, Valid F K h a (q i) ∧ ask F a (v (s i)) (q i) = some (c i))
    (l : ∀ i, Leaf (c i)) : Serviced F K (CallSource.pull e s) a q c := by
  obtain ⟨t,g,w⟩ := leaf_tests fit le z p s lim q c (fun i => (ok i).1) l
  exact ⟨t,g,fun i => (w i).mp (ok i).2⟩

theorem nonleaf (fit : 3 ≤ d) {H : Columns F n} (bad : Failure F K h H e a v)
    {s : Fin m → Fin n} {q : Fin m → Query F a} {c : Letters m}
    (ok : ∀ i, Valid F K h a (q i) ∧ ask F a (v (s i)) (q i) = some (c i))
    (no : ¬ Serviced F K (CallSource.pull e s) a q c) :
    ∃ i, ∃ t ∈ (c i).parts, t ≠ c i := by
  apply Classical.byContradiction
  intro none
  let k := max n (max d m)
  exact no (services fit (by unfold k; omega) bad.1 (bad.2.2.1 k (Nat.le_max_left _ _))
    (by unfold k; omega) ok (fun i t ht => Classical.byContradiction (fun e => none ⟨i,t,ht,e⟩)))

end Matching.Group
