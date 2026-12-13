import Plans

namespace Matching.Demand
open Live
variable {F : Frame} {Γ : Ctx} {a : Ty} {k : Nat} {P : Problem}

theorem success_iff (P : Problem) (σ : Candidate P) :
    Success P (values (model P) σ) ↔ Solves P σ := by
  have eq : read P (values (model P) σ) = (model P).observe (sub σ P.lhs) := by
    unfold read Frame.observe Frame.denote
    rw [eval_sub]
    rfl
  rw [Success,eq]
  constructor
  · intro h
    exact conv_iff.mpr (((model P).accurate_nf _).1 _ h).symm
  · intro h
    have t := ((model P).accurate_nf P.rhs).2 ⟨fun _ m => m,Nat.lt_succ_self _⟩
    unfold Frame.observe Frame.denote at t ⊢
    rw [h.semantic]
    exact t

def closed (F : Frame) (a : Ty) (p : Path F a) : Job F [] a := (F.env,p)

theorem one (t : Tm [] a) (m : a ∈ P.palette) (l : Long t) (g : Uses P.alphabet t)
    (ps : List (Path F a)) (h : Fits F k a (F.denote t) ps) :
    ∃ u : Tm [] a, Long u ∧ narrow (bound F P k) u = true ∧
      Same (see F a (F.denote t)) (see F a (F.denote u)) ps := by
  have ad := (binder_menu (P := P) (n := height t) t g (by simp) (by simp)).1 l m
  have r : Legal F true t (ps.map (closed F a)) := by
    intro j w
    obtain ⟨p,q,rfl⟩ := List.mem_map.mp w
    refine ⟨?_,fun _ => h.1 p q,h.2.1 p q⟩
    intro _ i; cases i
  have cost : costs (run F t) (ps.map (closed F a)) ≤ k := by
    rw [costs,List.map_map]
    exact h.2.2
  obtain ⟨u,y,_,d,p⟩ := rebuild t (by simp) ad (q := true) l g _ r cost
  exact ⟨u,y,d,fun i w => p _ (List.mem_map.mpr ⟨i,w,rfl⟩)⟩

theorem all (σ : Sub Γ []) (m : Γ ⊆ P.palette)
    (g : ∀ {a} (i : Var Γ a), Long (σ i) ∧ Uses P.alphabet (σ i))
    (s : Plan F Γ) (h : ∀ {a} (i : Var Γ a), Fits F k a (F.denote (σ i)) (s i)) :
    ∃ τ : Sub Γ [], AllLong τ (bound F P k) ∧ Pass F (values F σ) (values F τ) s := by
  induction Γ with
  | nil =>
    refine ⟨empty,?_,?_⟩ <;> intro _ i <;> cases i
  | cons a Γ ih =>
    obtain ⟨τ,z,w⟩ := ih (fun i => σ (.vs i)) (fun _ j => m (List.mem_cons_of_mem _ j))
      (fun i => g (.vs i)) (fun i => s (.vs i)) (fun i => h (.vs i))
    obtain ⟨u,l,d,p⟩ := one (P := P) _ (m List.mem_cons_self) (g .vz).1 (g .vz).2 _ (h .vz)
    refine ⟨push u τ,?_,?_⟩
    · intro b i
      cases i with
      | vz => exact ⟨l,d⟩
      | vs j => exact z j
    · intro b i
      cases i with
      | vz => exact p
      | vs j => exact w j

def widthLimit (P : Problem) (k : Nat) := bound (model P) P k

theorem sufficient (p : Supported P k) (e : Solvable P) :
    ExistsWidth P (widthLimit P k) := by
  obtain ⟨_,q⟩ := (eventually P).mp e
  obtain ⟨σ,h,g⟩ := search_iff.mp q
  obtain ⟨s,r,keep⟩ := p _ ((success_iff P σ).mpr h)
  have m : P.unknowns ⊆ P.palette := fun a w =>
    List.mem_flatMap.mpr ⟨a,List.mem_append_left _ w,a.mem_pieces⟩
  obtain ⟨τ,l,w⟩ := all (P := P) σ m (fun i => ⟨(g i).1,(g i).2.1⟩) s r
  exact ⟨τ,(success_iff _ _).mp (keep _ w),l⟩

def decideWith (P : Problem) (k : Nat) := Live.solve P (widthLimit P k)

theorem decision (h : guard P k = true) : decideWith P k = true ↔ Solvable P := by
  rw [decideWith,exact_width]
  exact ⟨fun ⟨σ,e,_⟩ => ⟨σ,e⟩,sufficient (guard_iff.mp h)⟩

/-- A failed sufficient test returns no verdict. -/
def decide? (P : Problem) (k : Nat) : Option Bool :=
  if guard P k then some (decideWith P k) else none

theorem verdict {b : Bool} (h : decide? P k = some b) : b = true ↔ Solvable P := by
  unfold decide? at h
  split at h
  · next e =>
    cases h
    exact decision e
  · cases h

end Matching.Demand
