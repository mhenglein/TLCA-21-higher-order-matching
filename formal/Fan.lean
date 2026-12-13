import DemandDecision

/-! Two useful operations on valid values. Calling the supplied function
    once spends no output. Pairing two results permits two lists of tests. -/
namespace Matching.Demand
open Visibility
variable {F : Frame} {a b : Ty} {i : Nat}

theorem call (x : F.Value a) (v : Valid F a x) :
    Valid F ((a ⇒ .atom i) ⇒ .atom i) (fun k => k x) := by
  apply arrow.mpr
  intro k
  refine ⟨rfl,?_⟩
  intro p c h
  let s : Path F (a ⇒ .atom i) := (x,p)
  have z : Test F (a ⇒ .atom i) s := (pair x p).mpr ⟨v,rfl⟩
  have eq : see F (a ⇒ .atom i) k s = some c := h
  refine ⟨[s],?_,?_,?_,fun y e => (e s List.mem_cons_self).trans eq⟩
  · intro u m; rw [List.mem_singleton.mp m]; exact z
  · intro u m; rw [List.mem_singleton.mp m]; exact ⟨_,eq⟩
  · simp only [costs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,eq,size]
    exact Nat.le_refl _

def join (F : Frame) (i r : Nat) (x y : F.Value (.atom i)) :=
  F.interp (.atom i ⇒ .atom i ⇒ .atom i) r x y

theorem joined {x y : F.Value (.atom i)} {r : Nat} {p : Path F (.atom i)} {c : Code}
    (h : see F (.atom i) (join F i r x y) p = some c) :
    ∃ s t, see F (.atom i) x p = some s ∧ see F (.atom i) y p = some t ∧
      heads s + heads t ≤ heads c ∧ ∀ u v, see F (.atom i) u p = some s →
        see F (.atom i) v p = some t → see F (.atom i) (join F i r u v) p = some c := by
  let tree (u v : F.Value (.atom i)) (n : Nat) :=
    Frame.combine (.atom i) (Frame.combine (.atom i) (some (.con r)) (F.read u n)) (F.read v n)
  obtain ⟨l,e,m⟩ := (F.clipped (tree x y) p.val c).mp h
  unfold tree at e
  cases hx : F.read x p.val <;> rw [hx] at e
  · cases e
  cases hy : F.read y p.val <;> rw [hy] at e
  · cases e
  cases e
  refine ⟨_,_,hx,hy,?_,?_⟩
  · simp only [heads]; omega
  · intro u v a b
    apply (F.clipped (tree u v) _ _).mpr
    refine ⟨l,?_,m⟩
    change F.read u p.val = _ at a
    change F.read v p.val = _ at b
    unfold tree
    erw [a,b]
    rfl

theorem fork (r : Nat) (f g : F.Value (a ⇒ .atom i))
    (vf : Valid F (a ⇒ .atom i) f) (vg : Valid F (a ⇒ .atom i) g) :
    Valid F (a ⇒ .atom i) (fun x => join F i r (f x) (g x)) := by
  apply arrow.mpr
  intro x
  refine ⟨rfl,?_⟩
  intro p c h
  obtain ⟨s,t,hs,ht,l,q⟩ := joined h
  obtain ⟨us,u,e,d,b⟩ := (arrow.mp vf x).2 p s hs
  obtain ⟨vs,v,k,j,w⟩ := (arrow.mp vg x).2 p t ht
  refine ⟨us ++ vs,?_,?_,?_,?_⟩
  · intro z m; exact (List.mem_append.mp m).elim (u z) (v z)
  · intro z m; exact (List.mem_append.mp m).elim (e z) (k z)
  · rw [costs,List.map_append,List.sum_append]
    exact Nat.le_trans (Nat.add_le_add d j) l
  · intro y p'
    exact q _ _ (b y (fun _ m => p' _ (List.mem_append_left _ m)))
      (w y (fun _ m => p' _ (List.mem_append_right _ m)))

def single (v : Tm [a] b) (t : Tm [] b) : Problem := ⟨[a],b,v,t⟩

theorem single_guard (v : Tm [a] b) (t : Tm [] b)
    (h : Valid (frame t) (a ⇒ b) ((frame t).denote (.lam v))) :
    guard (single v t) (heads (nf t)) = true := by
  let F := frame t
  let f := F.denote (.lam v)
  have applyEq (e : Assignment F.Base [a]) : eval F.interp e v = f (e .vz) := by
    change eval F.interp e v = eval F.interp (extend (e .vz) F.env) v
    congr 1
    funext _ i
    cases i with
    | vz => rfl
    | vs i => cases i
  apply guard_iff.mpr
  intro e z
  change (F.view b).down (eval F.interp e v) 0 = some (nf t) at z
  erw [applyEq e] at z
  obtain ⟨p,d,_,u,w,r⟩ := (views F b).1 _ _ _ z
  obtain ⟨l,g,y,c,j⟩ := (arrow.mp h (e .vz)).2 p d u
  refine ⟨extendPlan (Γ := []) F l (fun i => nomatch i),?_,?_⟩
  · intro _ i
    cases i with
    | vz => exact ⟨g,y,Nat.le_trans c w⟩
    | vs i => cases i
  · intro q pass
    change (F.view b).down (eval F.interp q v) 0 = some (nf t)
    erw [applyEq q]
    exact r _ (j _ (pass .vz))

end Matching.Demand
