import Profiles

/-! Each request fixes the environment as well as the argument list.
    Pull a list back first to the argument. Only after rebuilding the
    argument do we choose the requests on the function prefix. -/
namespace Matching.Demand
open Visibility

abbrev Job (F : Frame) (Γ : Ctx) (a : Ty) := Assignment F.Base Γ × Path F a

variable {F : Frame} {a b : Ty} {Γ : Ctx} {q : Bool} {n : Nat}

def run (F : Frame) (t : Tm Γ a) (j : Job F Γ a) := see F a (eval F.interp j.1 t) j.2

def Legal (F : Frame) (q : Bool) (t : Tm Γ a) (js : List (Job F Γ a)) :=
  ∀ j ∈ js, Ready F j.1 ∧ (q = true → Test F a j.2) ∧ ∃ c, run F t j = some c

theorem length (t : Tm Γ a) (js : List (Job F Γ a)) (p : Legal F q t js)
    (h : costs (run F t) js ≤ n) : js.length ≤ n :=
  Nat.le_trans (length_le (f := run F t) (fun j m => (p j m).2.2)) h

def liftJob (F : Frame) (a b : Ty) (j : Job F Γ (a ⇒ b)) : Job F (a :: Γ) b :=
  (extend j.2.1 j.1,j.2.2)

theorem body (t : Tm (a :: Γ) b) (js : List (Job F Γ (a ⇒ b)))
    (h : Legal F true (.lam t) js) :
    Legal F true t (js.map (liftJob F a b)) ∧
    costs (run F t) (js.map (liftJob F a b)) = costs (run F (.lam t)) js ∧
    ∀ u, Same (run F t) (run F u) (js.map (liftJob F a b)) →
      Same (run F (.lam t)) (run F (.lam u)) js := by
  refine ⟨?_,?_,?_⟩
  · intro v m
    obtain ⟨j,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨r,p,s⟩ := h j w
    obtain ⟨x,y⟩ := (pair j.2.1 j.2.2).mp (p rfl)
    exact ⟨ready r x,fun _ => y,s⟩
  · rw [costs,costs,List.map_map]
    rfl
  · exact fun _ u j m => u _ (List.mem_map.mpr ⟨j,m,rfl⟩)

def supply (F : Frame) (a b : Ty) (v : Tm Γ a) (j : Job F Γ b) : Job F Γ (a ⇒ b) :=
  (j.1,eval F.interp j.1 v,j.2)

theorem function (f : Tm Γ (a ⇒ b)) (u v : Tm Γ a) (js : List (Job F Γ b))
    (h : Legal F q (.app f u) js)
    (e : Same (run F (.app f u)) (run F (.app f v)) js) :
    Legal F false f (js.map (supply F a b v)) ∧
    costs (run F f) (js.map (supply F a b v)) = costs (run F (.app f u)) js ∧
    ∀ g, Same (run F f) (run F g) (js.map (supply F a b v)) →
      Same (run F (.app f u)) (run F (.app g v)) js := by
  refine ⟨?_,?_,?_⟩
  · intro w p
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp p
    obtain ⟨r,_,c,s⟩ := h j m
    exact ⟨r,fun z => (nomatch z), c,(e j m).trans s⟩
  · rw [costs,costs,List.map_map]
    exact congrArg List.sum (List.map_inj_left.mpr (fun j m => congrArg size (e j m)))
  · exact fun g s j m => (s _ (List.mem_map.mpr ⟨j,m,rfl⟩)).trans (e j m)

theorem argument (f : Tm Γ (a ⇒ b)) (u : Tm Γ a) (d : Head f) (js : List (Job F Γ b))
    (h : Legal F q (.app f u) js) :
    ∃ ks, Legal F true u ks ∧ costs (run F u) ks ≤ costs (run F (.app f u)) js ∧
      ∀ v, Same (run F u) (run F v) ks →
        Same (run F (.app f u)) (run F (.app f v)) js := by
  induction js with
  | nil =>
    refine ⟨[],?_,Nat.le_refl _,?_⟩
    · intro _ m; cases m
    · intro _ _ _ m; cases m
  | cons j js ih =>
    obtain ⟨ks,hk,lk,rk⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    obtain ⟨r,_,c,z⟩ := h j List.mem_cons_self
    obtain ⟨ps,good,hit,l,p⟩ :=
      (arrow.mp (neutral r d) (eval F.interp j.1 u)).2 j.2 c z
    let tag : Path F a → Job F Γ a := fun s => (j.1,s)
    refine ⟨ps.map tag ++ ks,?_,?_,?_⟩
    · intro i m
      rcases List.mem_append.mp m with w | w
      · obtain ⟨s,t,rfl⟩ := List.mem_map.mp w
        exact ⟨r,fun _ => good _ t,hit _ t⟩
      · exact hk i w
    · simp only [costs,List.map_append,List.map_map,List.sum_append,List.map_cons,List.sum_cons,z,size]
      exact Nat.add_le_add l lk
    · intro v same i m
      rcases List.mem_cons.mp m with rfl | w
      · rw [z]
        exact p (eval F.interp i.1 v) (fun s t =>
          same _ (List.mem_append_left _ (List.mem_map.mpr ⟨s,t,rfl⟩)))
      · exact rk v (fun _ t => same _ (List.mem_append_right _ t)) _ w

end Matching.Demand
