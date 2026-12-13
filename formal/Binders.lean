import Rank
import Interpolation

/-! The remaining combinatorial obligation can be stated without reference
to semantic tables, finite menus or the application's syntax depth. -/
namespace Matching

def height : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .var _ | _, _, .con _ => 0
  | _, _, .lam t => height t + 1
  | _, _, .app f s => max (height f) (height s)

variable {P : Problem} {Γ : Ctx} {a : Ty} {n : Nat}

theorem palette_symbol {i : Nat} (h : Allowed P.alphabet a i)
    (base : Ty.atom a.result ∈ P.palette) : a ∈ P.palette := by
  rcases h with h | ⟨j,rfl,_⟩
  · exact List.mem_flatMap.mpr ⟨a,List.mem_append_right _
      (List.mem_map.mpr ⟨(a,i),h,rfl⟩),a.mem_pieces⟩
  · exact base

/-- The subformula property for an arbitrary number of atoms. No ranking
    hypothesis and no bound on applications. -/
theorem binder_menu (t : Tm Γ a) (g : Uses P.alphabet t)
    (ctx : Γ ⊆ P.palette) (le : Γ.length + height t ≤ n) :
    (Long t → a ∈ P.palette → Admitted (problemMenu P n) t) ∧
    (Head t → Ty.atom a.result ∈ P.palette →
      a ∈ P.palette ∧ Admitted (problemMenu P n) t) := by
  induction t with
  | var x =>
    exact ⟨fun _ m => menu_mem ctx le m,fun _ _ => ⟨ctx x.mem,menu_mem ctx le (ctx x.mem)⟩⟩
  | con i =>
    exact ⟨fun _ m => menu_mem ctx le m,fun _ root =>
      ⟨palette_symbol g root,menu_mem ctx le (palette_symbol g root)⟩⟩
  | @lam a Γ b t ih =>
    constructor
    · intro l m
      cases l with
      | lam h =>
        obtain ⟨ma,mb⟩ := palette_closed m
        have c : a :: Γ ⊆ P.palette := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | p
          · exact ma
          · exact ctx p
        have d : (a :: Γ).length + height t ≤ n := by
          simp only [height,List.length_cons] at le ⊢
          omega
        exact ⟨menu_mem ctx (Nat.le_trans (Nat.le_add_right _ _) le) m,
          (ih g c d).1 h mb⟩
    · intro h; cases h
  | @app Γ a b f t ihf iht =>
    have k : Head (.app f t) → Ty.atom b.result ∈ P.palette →
        b ∈ P.palette ∧ Admitted (problemMenu P n) (.app f t) := by
      intro h root
      cases h with
      | app hf ht =>
        simp only [height] at le
        have lf : Γ.length + height f ≤ n := by omega
        have lt : Γ.length + height t ≤ n := by omega
        obtain ⟨m,p⟩ := (ihf g.1 ctx lf).2 hf root
        obtain ⟨ma,mb⟩ := palette_closed m
        exact ⟨mb,menu_mem ctx (by omega) mb,p,(iht g.2 ctx lt).1 ht ma⟩
    refine ⟨?_,k⟩
    intro l m
    cases l with
    | base hf => exact (k hf (result_mem m)).2

theorem menu_height {t : Tm Γ a} (h : Admitted (problemMenu P n) t) :
    Γ.length + height t ≤ n := by
  have bound : ∀ {Γ a}, (Γ,a) ∈ problemMenu P n → List.length Γ ≤ n := by
    intro Δ b mem
    obtain ⟨Θ,m,p⟩ := List.mem_flatMap.mp mem
    obtain ⟨c,_,eq⟩ := List.mem_map.mp p
    cases eq
    clear h mem p
    induction n generalizing Δ with
    | zero =>
      have q : Δ = [] := List.mem_singleton.mp m
      subst Δ; exact Nat.le_refl _
    | succ n ih =>
      rcases List.mem_cons.mp m with rfl | p
      · exact Nat.zero_le _
      obtain ⟨Ξ,q,s⟩ := List.mem_flatMap.mp p
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp s
      exact Nat.succ_le_succ (ih q)
  induction t with
  | var | con => exact bound h
  | lam t ih =>
    have k := ih h.2
    simp only [height,List.length_cons] at k ⊢
    omega
  | app f s ihf ihs =>
    have x := ihf h.2.1
    have y := ihs h.2.2
    simp only [height]
    omega

def HasHeight (P : Problem) (n : Nat) := ∃ σ, Solves P σ ∧ ∀ {a} (x : Var P.unknowns a),
  Long (σ x) ∧ Uses P.alphabet (σ x) ∧ height (σ x) ≤ n

def solveHeight (P : Problem) (n : Nat) := solveIn P (problemMenu P n)

theorem height_iff (P : Problem) (n : Nat) :
    solveHeight P n = true ↔ HasHeight P n := by
  rw [solveHeight,solveIn_iff]
  constructor
  · rintro ⟨σ,e,g⟩
    refine ⟨σ,e,?_⟩
    intro a x
    obtain ⟨l,k,p⟩ := g x
    exact ⟨l,k,by simpa using menu_height p⟩
  · rintro ⟨σ,e,g⟩
    refine ⟨σ,e,?_⟩
    intro a x
    obtain ⟨l,k,p⟩ := g x
    have m : a ∈ P.palette := List.mem_flatMap.mpr
      ⟨a,List.mem_append_left _ x.mem,a.mem_pieces⟩
    exact ⟨l,k,(binder_menu (n := n) _ k (by simp) (by simpa using p)).1 l m⟩

theorem height_decision (bound : Problem → Nat)
    (h : ∀ P, Solvable P → HasHeight P (bound P)) (P : Problem) :
    solveHeight P (bound P) = true ↔ Solvable P :=
  ⟨solveIn_sound,fun p => (height_iff _ _).mpr (h P p)⟩

end Matching
