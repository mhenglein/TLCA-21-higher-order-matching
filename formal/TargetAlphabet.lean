import Neutral
import Relabel

/-! Stirling's Remark 5.1 credits a related observation to Padovani.
    Use one fresh ground constant per atom. Here we replace symbols
    throughout the open input and reflect success at a fixed target. -/
namespace Matching.TargetAlphabet
open Exposure

variable {Γ Δ : Ctx} {a b : Ty} {K : Sig} {j : Nat}

def marker (K : Sig) := peak (K.map Prod.snd) + 1

theorem fresh (a : Ty) (K : Sig) : (a,marker K) ∉ K := by
  intro m
  have k : marker K ≤ peak (K.map Prod.snd) := le_peak (List.mem_map.mpr ⟨_,m,rfl⟩)
  exact Nat.not_succ_le_self _ k

def stop (K : Sig) : (Γ : Ctx) → (a : Ty) → Tm Γ a
  | _, .atom _ => .con (marker K)
  | Γ, .arr a b => .lam (stop K (a :: Γ) b)

def image (K : Sig) : Relabel.Image :=
  fun a j => if (a,j) ∈ K then .con j else stop K [] a

theorem closed (K : Sig) (a : Ty) (σ : Sub Γ Δ) :
    sub σ (stop K Γ a) = stop K Δ a := by
  induction a generalizing Γ Δ with
  | atom => rfl
  | arr _ _ _ h => exact congrArg Tm.lam (h (slift σ))

theorem named (K : Sig) (Γ : Ctx) (a : Ty) (j : Nat) :
    Relabel.map (image K) (.con j : Tm Γ a) =
    if (a,j) ∈ K then .con j else stop K Γ a := by
  rw [Relabel.map,image]
  split
  · rfl
  · exact closed _ _ _

theorem stays (K : Sig) (Γ : Ctx) (a : Ty) :
    Relabel.map (image K) (stop K Γ a) = stop K Γ a := by
  induction a generalizing Γ with
  | atom => rw [stop,named,ite_eq_right (fresh _ _)]; rfl
  | arr _ _ _ h => exact congrArg Tm.lam (h _)

theorem twice (K : Sig) (t : Tm Γ a) :
    Relabel.map (image K) (Relabel.map (image K) t) = Relabel.map (image K) t := by
  induction t with
  | var => rfl
  | con =>
    rw [named]
    split
    · next h => rw [named,ite_eq_left h]
    · exact stays _ _ _
  | lam _ h => exact congrArg Tm.lam h
  | app _ _ l r => simp only [Relabel.map,l,r]

def Allowed (K : Sig) (a : Ty) (j : Nat) :=
  (a,j) ∈ K ∨ (∃ i, a = Ty.atom i ∧ j = marker K)

def Clean (K : Sig) (t : Tm Γ a) := ∀ k ∈ symbols t, Allowed K k.1 k.2

theorem fixed {t : Tm Γ a} (h : symbols t ⊆ K) : Relabel.map (image K) t = t := by
  induction t with
  | var => rfl
  | con => rw [named,ite_eq_left (h List.mem_cons_self)]
  | lam _ ih => exact congrArg Tm.lam (ih h)
  | app _ _ l r =>
    exact congr (congrArg Tm.app (l (fun _ m => h (List.mem_append_left _ m))))
      (r (fun _ m => h (List.mem_append_right _ m)))

def Kept (K : Sig) (t u : Tm Γ a) :=
  Conv (Relabel.map (image K) t) u ∧ Clean K u ∧ (symbols u ⊆ K → t = u)

theorem applied {f g : Tm Γ (a ⇒ b)} {x y : Tm Γ a}
    (l : Kept K f g) (r : Kept K x y) : Kept K (.app f x) (.app g y) := by
  refine ⟨.app l.1 r.1,?_,?_⟩
  · intro k m
    exact (List.mem_append.mp m).elim (l.2.1 k) (r.2.1 k)
  · intro h
    rw [l.2.2 (fun _ m => h (List.mem_append_left _ m)),r.2.2 (fun _ m => h (List.mem_append_right _ m))]

theorem failed {t : Tm Γ (.atom j)}
    (h : Conv (Relabel.map (image K) t) (stop K Γ (.atom j))) :
    Kept K t (stop K Γ (.atom j)) := by
  refine ⟨h,?_,fun m => False.elim (fresh _ K (m List.mem_cons_self))⟩
  intro k m
  have e : k = (Ty.atom j,marker K) := List.mem_singleton.mp m
  subst k
  exact Or.inr ⟨j,rfl,rfl⟩

theorem normal_forms (K : Sig) (t : Tm Γ a) :
    (Long t → ∃ u, Long u ∧ Kept K t u) ∧
    (Head t → (∃ u, Head u ∧ Kept K t u) ∨ Conv (Relabel.map (image K) t) (stop K Γ a)) := by
  induction t with
  | var x =>
    have h : Kept K (.var x) (.var x) := ⟨.refl _,(by intro _ m; cases m),fun _ => rfl⟩
    constructor
    · intro l; cases l; exact ⟨_,.base (.var _),h⟩
    · exact fun _ => Or.inl ⟨_,.var _,h⟩
  | @con Γ a j =>
    by_cases h : (a,j) ∈ K
    · have e : Kept K (.con j : Tm Γ a) (.con j) := by
        refine ⟨by rw [named,ite_eq_left h]; exact .refl _,?_,fun _ => rfl⟩
        intro k m
        have x : k = (a,j) := List.mem_singleton.mp m
        subst k
        exact Or.inl h
      constructor
      · intro l; cases l; exact ⟨_,.base (.con _),e⟩
      · exact fun _ => Or.inl ⟨_,.con _,e⟩
    · have e : Conv (Relabel.map (image K) (.con j : Tm Γ a)) (stop K Γ a) := by
        rw [named,ite_eq_right h]; exact .refl _
      constructor
      · intro l; cases l; exact ⟨_,.base (.con _),failed e⟩
      · exact fun _ => Or.inr e
  | lam t h =>
    refine ⟨?_,fun k => nomatch k⟩
    intro l
    cases l with
    | lam k =>
      obtain ⟨u,p,e⟩ := h.1 k
      exact ⟨_,.lam p,.lam e.1,e.2.1,fun m => congrArg Tm.lam (e.2.2 m)⟩
  | @app Γ a b f x l r =>
    have g : Head (.app f x) → (∃ u, Head u ∧ Kept K (.app f x) u) ∨
        Conv (Relabel.map (image K) (.app f x)) (stop K Γ b) := by
      intro k
      cases k with
      | app h m =>
        obtain ⟨v,p,e⟩ := r.1 m
        rcases l.2 h with ⟨u,q,d⟩ | c
        · exact Or.inl ⟨_,.app q p,applied d e⟩
        · have z := Conv.beta (stop K (a :: Γ) b) v
          rw [closed] at z
          exact Or.inr ((Conv.app c e.1).trans z)
    refine ⟨?_,g⟩
    intro h
    cases h with
    | base q =>
      rcases g q with ⟨u,m,k⟩ | k
      · exact ⟨_,.base m,k⟩
      · exact ⟨_,.base (.con _),failed k⟩

def form (K : Sig) (s : Tm Γ a) := normal (Relabel.map (image K) s)

theorem characterized (K : Sig) (t : Tm Γ a) : Kept K (normal t) (form K t) := by
  obtain ⟨u,l,h⟩ := (normal_forms K _).1 (correct t).2
  have m := (Relabel.respects (image K) (correct t).1).trans h.1
  rw [form,same m,Exposure.fixed l]
  exact h

theorem reflects {s t : Tm Γ a} (l : Long t) (e : symbols t ⊆ K)
    (h : Conv (Relabel.map (image K) s) t) : Conv s t := by
  have u := (characterized K s).2.2
  rw [form,same h,Exposure.fixed l] at u
  rw [← u e]
  exact (correct s).1

def clean (P : Problem) : Problem :=
  let t := normal P.rhs
  ⟨P.unknowns,P.result,form (symbols t) P.lhs,t⟩

theorem equivalent (P : Problem) : Solvable (clean P) ↔ Solvable P := by
  let t := normal P.rhs
  let K := symbols t
  let F := image K
  have tar : Conv P.rhs t ∧ Long t := correct _
  have left : Conv (Relabel.map F P.lhs) (form K P.lhs) := (correct _).1
  have eq : Relabel.map F t = t := fixed (fun _ m => m)
  change (∃ σ : Candidate P, Conv (sub σ (form K P.lhs)) t) ↔ Solvable P
  constructor
  · rintro ⟨σ,h⟩
    have e := Relabel.respects F ((left.subst σ).trans h)
    rw [Relabel.replace,eq] at e
    have z : Relabel.map F (Relabel.map F P.lhs) = Relabel.map F P.lhs := twice K _
    rw [z,← Relabel.replace] at e
    exact ⟨σ,(reflects tar.2 (K := K) (fun _ m => m) e).trans tar.1.symm⟩
  · rintro ⟨σ,h⟩
    have k := Relabel.respects F (Conv.trans h tar.1)
    rw [Relabel.replace,eq] at k
    exact ⟨_,(left.symm.subst _).trans k⟩

def restrictSub (K : Sig) {Γ : Ctx} (σ : Sub Γ []) : Sub Γ [] :=
  fun x => form K (σ x)

/-- The old left side remains unchanged. -/
theorem on_answers {P : Problem} (σ : Candidate P) (h : Solves P σ) :
    Solves P (restrictSub (symbols (normal P.rhs)) σ) := by
  let t := normal P.rhs
  let K := symbols t
  let F := image K
  have r : Conv P.rhs t ∧ Long t := correct _
  have e := Relabel.respects F (Conv.trans h r.1)
  rw [Relabel.replace,show Relabel.map F t = t from fixed (fun _ u => u)] at e
  apply Conv.trans _ r.1.symm
  apply reflects r.2 (K := K) (fun _ m => m)
  rw [Relabel.replace]
  apply Conv.trans _ e
  apply sub_congr
  intro b j
  have z := Relabel.respects F (correct (Relabel.map F (σ j))).1
  rw [show Relabel.map F (Relabel.map F (σ j)) = Relabel.map F (σ j) from twice K _] at z
  exact z.symm

end Matching.TargetAlphabet
