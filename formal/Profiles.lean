import AccessView

/-! Only the values seen in a finite list of environments distinguish
    variables of the same type. Merge them after rebuilding each parent. -/
namespace Matching.Demand
open Live Saturation
variable {F : Frame} {a b : Ty} {Γ T : Ctx} {k n : Nat} {q : Bool} {K : Sig}

abbrev Profile (F : Frame) := Σ a : Ty, List (F.Value a)

def profiles (F : Frame) (T : Ctx) (k : Nat) : List (Profile F) :=
  T.flatMap fun a => match a with
    | .atom _ => []
    | t@(.arr _ _) => (lists (F.table t) k).map (fun v => ⟨t,v⟩)

def column (F : Frame) (es : List (Assignment F.Base Γ)) (x : Var Γ a) :=
  es.map (fun e => e x)

/-- One number per profile. The default for an absent profile is immaterial. -/
theorem choose_levels (F : Frame) (es : List (Assignment F.Base Γ)) :
    ∃ r : Profile F → Nat, ∀ {a} (x : Var Γ a),
      ∃ y : Var Γ a, column F es y = column F es x ∧
        y.level = r ⟨a,column F es x⟩ := by
  have localChoice (p : Profile F) : ∃ j, ∀ x : Var Γ p.1,
      column F es x = p.2 → ∃ y : Var Γ p.1, column F es y = p.2 ∧ y.level = j := by
    by_cases h : ∃ x : Var Γ p.1, column F es x = p.2
    · obtain ⟨x,e⟩ := h
      exact ⟨x.level,fun _ _ => ⟨x,e,rfl⟩⟩
    · exact ⟨0,fun x e => False.elim (h ⟨x,e⟩)⟩
  exact ⟨fun p => Classical.choose (localChoice p),
    fun {a} x => Classical.choose_spec (localChoice ⟨a,column F es x⟩) x rfl⟩

theorem compress (F : Frame) (es : List (Assignment F.Base Γ)) (len : es.length ≤ k)
    (ctx : Γ ⊆ T) :
    ∃ ρ : Ren Γ Γ, (∀ e ∈ es, ∀ {a} (x : Var Γ a), e (ρ x) = e x) ∧
      ∀ {a} (t : Tm Γ a), width (ren ρ t) ≤ (profiles F T k).length := by
  obtain ⟨r,sel⟩ := choose_levels F es
  let ρ : Ren Γ Γ := fun x => Classical.choose (sel x)
  have good {a} (x : Var Γ a) :
      column F es (ρ x) = column F es x ∧ (ρ x).level = r ⟨a,column F es x⟩ :=
    Classical.choose_spec (sel x)
  refine ⟨ρ,?_,?_⟩
  · intro e m a x
    exact List.map_inj_left.mp (good x).1 e m
  · intro a t
    have subl : active (ren ρ t) ⊆ (profiles F T k).map r := by
      intro j m
      have h := mem.mp m
      rw [← as_ren] at h
      obtain ⟨i,u,e⟩ := (change_refs t (simple_ren ρ) (moves (simple_ren ρ))).mp h
      obtain ⟨b,c,x,rfl⟩ := owner u
      rw [maps] at e
      refine List.mem_map.mpr ⟨⟨_,column F es x⟩,List.mem_flatMap.mpr
        ⟨b ⇒ c,ctx x.mem,List.mem_map.mpr ⟨_,covers (F.table (b ⇒ c)) (column F es x) ?_,rfl⟩⟩,
        (good x).2.symm.trans e⟩
      rw [column,List.length_map]
      exact len
    exact Nat.le_trans ((unique _).length_le_of_subset subl) (Nat.le_of_eq (List.length_map _))

def Below (n : Nat) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, _, .app f t => narrow n f = true ∧ narrow n t = true
  | _, _, .lam t => narrow n t = true
  | _, _, _ => True

theorem narrow_after (t : Tm Γ a) (ρ : Ren Γ Γ) (d : Below n t)
    (l : width (ren ρ t) ≤ n) : narrow n (ren ρ t) = true := by
  cases t with
  | var => exact decide_eq_true l
  | con => rfl
  | app f u =>
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true l,(Bool.and_eq_true _ _).mpr
      ⟨ren_narrow f ρ d.1,ren_narrow u ρ d.2⟩⟩
  | lam t =>
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true l,ren_narrow t (rlift ρ) d⟩

theorem merge (F : Frame) (es : List (Assignment F.Base Γ)) (len : es.length ≤ k)
    (ctx : Γ ⊆ T) (t : Tm Γ a) (l : Form t q) (g : Uses K t)
    (d : Below (profiles F T k).length t) :
    ∃ u : Tm Γ a, Form u q ∧ Uses K u ∧ narrow (profiles F T k).length u = true ∧
      ∀ e ∈ es, eval F.interp e u = eval F.interp e t := by
  obtain ⟨ρ,ok,w⟩ := compress F es len ctx
  obtain ⟨m,_,p,z⟩ := Ground.ren_shape t ρ g
  refine ⟨ren ρ t,?_,m,narrow_after t ρ d (w t),?_⟩
  · cases q with
    | true => exact p l
    | false => exact z l
  · intro e h
    rw [eval_ren]
    congr 1
    funext b x
    exact ok e h x

end Matching.Demand
