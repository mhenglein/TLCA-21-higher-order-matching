import TraceCutPick
import GroundDecision

/-! A substitution changes only ground variables apart from a
renaming. Free functions in the inserted terms have levels below
d. Only the width of the receiving term pays those d units. -/
namespace Matching.TraceCut

open Live (Moves refs active width narrow up change_refs as_ren simple_ren)

variable {Γ Δ : Ctx} {a : Ty} {n d i j : Nat} {σ : Sub Γ Δ} {φ : Nat → Nat}

structure Insert (σ : Sub Γ Δ) (φ : Nat → Nat) (d n : Nat) : Prop where
  moves : Moves σ φ
  ground : ∀ {i} (x : Var Γ (.atom i)), Long (σ x) ∧ narrow n (σ x) = true ∧
    ∀ j ∈ refs (σ x), j < d

theorem ground_var (x : Var Γ (.atom i)) (n : Nat) : narrow n (.var x) = true := by
  have e : active (.var x) = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun _ h => by
      have p := Live.mem.mp h
      simp [refs] at p
  simp [narrow,width,e]

theorem Insert.under (h : Insert σ φ d n) :
    Insert (slift (b := a) σ) (up Γ Δ φ) d n := by
  refine ⟨Live.lift h.moves,?_⟩
  intro i x
  cases x with
  | vz => exact ⟨.base (.var _),ground_var _ _,
      fun _ p => nomatch p⟩
  | vs x =>
    obtain ⟨l,w,r⟩ := h.ground x
    refine ⟨(Cellular.keeps _ shift).1 l,Live.ren_narrow _ _ w,?_⟩
    intro j m
    rw [slift,← as_ren] at m
    have e : Moves (Live.asSub (shift : Ren Δ (a :: Δ))) id := fun v => ⟨_,rfl,rfl⟩
    obtain ⟨v,q,rfl⟩ := (change_refs _ (simple_ren _) e).mp m
    exact r v q

theorem old (t : Tm Γ a) (h : Insert σ φ d n)
    (m : j ∈ refs (sub σ t)) (p : d ≤ j) : ∃ i ∈ refs t, φ i = j := by
  induction t generalizing Δ φ with
  | @var Γ b x =>
    cases b with
    | atom => exact False.elim (Nat.not_lt_of_le p ((h.ground x).2.2 _ m))
    | arr =>
      obtain ⟨v,e,q⟩ := h.moves x
      dsimp only at e
      rw [sub,e,refs,List.mem_singleton] at m
      exact ⟨_,List.mem_singleton_self _,q.trans m.symm⟩
  | con => simp [sub,refs] at m
  | app f u l r =>
    rw [sub,refs] at m
    rw [refs]
    rcases List.mem_append.mp m with v | v
    · obtain ⟨k,g,e⟩ := l h v
      exact ⟨k,List.mem_append_left _ g,e⟩
    · obtain ⟨k,g,e⟩ := r h v
      exact ⟨k,List.mem_append_right _ g,e⟩
  | @lam b Γ c u ih =>
    rw [sub,refs,List.mem_filter,decide_eq_true_eq] at m
    obtain ⟨k,g,e⟩ := ih h.under m.1
    have ne : k ≠ Γ.length := by
      intro q
      rw [up,ite_eq_left q] at e
      exact Nat.ne_of_lt m.2 e.symm
    have lt := Live.in_scope g
    rw [List.length_cons] at lt
    rw [up,ite_eq_right ne] at e
    exact ⟨k,List.mem_filter.mpr ⟨g,decide_eq_true (by omega)⟩,e⟩

theorem added (t : Tm Γ a) (h : Insert σ φ d n) : width (sub σ t) ≤ width t + d := by
  have v : active (sub σ t) ⊆ (active t).map φ ++ List.range d := by
    intro j m
    by_cases p : j < d
    · exact List.mem_append_right _ (List.mem_range.mpr p)
    obtain ⟨i,q,r⟩ := old t h (Live.mem.mp m) (Nat.le_of_not_lt p)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,Live.mem.mpr q,r⟩)
  have y := (Live.unique _).length_le_of_subset v
  simpa only [width,List.length_append,List.length_map,List.length_range] using y

end Matching.TraceCut
