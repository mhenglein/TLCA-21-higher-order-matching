import PieceTests

/-! Merge tests at one target with the same vector of function values.
    A ground input varying across these tests can never occur in the
    symbolic result of a successful term. Replace it by a fresh constant. -/
namespace Matching.Pieces

open Visibility Cellular
variable {Γ Δ : Ctx} {a b : Ty} {k m i r : Nat} {I : Type}

theorem unshift {u v : Tm Γ a} (h : ren (shift (a := b)) u = ren shift v) : u = v := by
  have e := congrArg (sub (single (spare Γ b))) h
  rw [sub_ren, sub_ren] at e
  change sub vars u = sub vars v at e
  simpa only [sub_id] using e

/-- Equality after ground substitution detects every surviving coordinate. -/
theorem detect {p q : Fill Γ} (d : Tm Γ a)
    (h : plug p d = plug q d) (occ : (Ty.atom i,r) ∈ symbols d) :
    p i r = q i r := by
  induction d with
  | var => cases occ
  | @con _ a n =>
    simp only [symbols,List.mem_singleton,Prod.mk.injEq] at occ
    obtain ⟨rfl,rfl⟩ := occ
    exact h
  | app f u l z =>
    rw [plug,plug] at h
    have e := congrArg code h
    simp only [code,Code.app.injEq] at e
    cases List.mem_append.mp occ with
    | inl m => exact l (code_inj e.2.1) m
    | inr m => exact z (code_inj e.2.2) m
  | lam t ih =>
    rw [plug,plug] at h
    exact unshift (ih (p := lift p) (q := lift q) (Tm.lam.inj h) occ)

/-- A surviving occurrence cannot be filled by a name absent from the result. -/
theorem no_marker {p : Fill Γ} (d : Tm Γ a) (h : Fresh m (plug p d))
    (occ : (Ty.atom i,r) ∈ symbols d) : p i r ≠ .con m := by
  induction d with
  | var => cases occ
  | @con _ a n =>
    simp only [symbols,List.mem_singleton,Prod.mk.injEq] at occ
    obtain ⟨rfl,rfl⟩ := occ
    intro e
    rw [plug,e] at h
    exact (Nat.lt_irrefl m) (h _ List.mem_cons_self)
  | app f u l z =>
    cases List.mem_append.mp occ with
    | inl x => exact l (fun _ y => h _ (List.mem_append_left _ y)) x
    | inr x => exact z (fun _ y => h _ (List.mem_append_right _ y)) x
  | lam t ih =>
    intro e
    apply ih (p := lift p) h occ
    rw [lift,e]; rfl

theorem same_long {t u : Tm Γ a} (l : Long t) (k : Long u) (c : Conv t u) : t = u := by
  apply code_inj
  rw [← (Tally.long_code _).1 l, ← (Tally.long_code _).1 k, c.same_nf]

/-- Give an explicit condition on the new values. The group is nonempty. -/
def Combines (m : Nat) (p : I → Fill Γ) (z : Fill Γ) :=
  ∀ i r, (∀ j, z i r = p j i r) ∨
    (z i r = .con m ∧ ¬ ∀ j l, p j i r = p l i r)

theorem common_test (j₀ : I) {p : I → Fill Γ} {z : Fill Γ}
    (c : Combines m p z) (np : ∀ j, NormalFill (p j)) (nz : NormalFill z)
    (d : Tm Γ a) {t : Tm Γ a} (lt : Long t) (ht : Fresh m t) :
    Conv (plug z d) t ↔ ∀ j, Conv (plug (p j) d) t := by
  obtain ⟨v,hv,lv,_⟩ := normal_exists d
  constructor
  · intro h j
    have e := same_long ((shape nz v).1 lv) lt ((restore z hv).symm.trans h)
    apply (restore _ hv).trans
    apply Conv.trans _ ((restore z hv).symm.trans h)
    apply agree
    intro i r occ
    rcases c i r with eq | ⟨eq,_⟩
    · rw [eq j]; exact .refl _
    exact False.elim (no_marker v (e.symm ▸ ht : Fresh m (plug z v)) occ eq)
  · intro ok
    have e (j : I) := same_long ((shape (np j) v).1 lv) lt ((restore _ hv).symm.trans (ok j))
    apply (restore _ hv).trans
    apply Conv.trans _ ((restore _ hv).symm.trans (ok j₀))
    apply agree
    intro i r occ
    rcases c i r with eq | ⟨_,bad⟩
    · rw [eq j₀]; exact .refl _
    exact False.elim (bad (fun j l => detect v ((e j).trans (e l).symm) occ))

open Classical in
/-- Unchanged coordinates are read from one actual row. Other ground
    coordinates receive a fresh constant. Function arguments are shared. -/
noncomputable def combine (m : Nat) (j₀ : I) (g : I → Sub Γ Δ) : Sub Γ Δ
  | .atom _, x =>
    if ∀ j, g j₀ x = g j x then g j₀ x else .con m
  | .arr _ _, x => g j₀ x

theorem combine_long (j₀ : I) {g : I → Sub Γ Δ}
    (l : ∀ j {i} (x : Var Γ (.atom i)), Long (g j x))
    {i} (x : Var Γ (.atom i)) : Long (combine m j₀ g x) := by
  rw [combine]
  split
  · exact l _ _
  · exact .base (.con _)

theorem recover_combine (m k : Nat) (j₀ : I) (g : I → Sub Γ Δ) :
    Combines m (fun j => recover k (g j)) (recover k (combine m j₀ g)) := by
  intro i r
  induction Γ with
  | nil => exact .inl fun _ => rfl
  | cons a Γ ih =>
    by_cases h : a = .atom i ∧ k + Γ.length = r
    · obtain ⟨rfl,rfl⟩ := h
      simp only [recover, dite_eq_left, true_and, eq_self, combine]
      split
      · exact .inl (by assumption)
      · next bad => exact .inr ⟨rfl,fun e => bad (e j₀)⟩
    · let t : I → Sub Γ Δ := fun j {_} x => g j (.vs x)
      have eq : (fun {b} (x : Var Γ b) => combine m j₀ g (.vs x)) = @combine Γ Δ I m j₀ t := by
        funext b x
        cases b <;> rfl
      simp only [recover,dite_eq_right h]
      rw [eq]
      exact ih t

/-- A single test is equivalent to the whole group for every fresh
    candidate, even when the tests take place in an open binder context. -/
theorem one_test (j₀ : I) {g : I → Sub Γ Δ} {s : Tm Γ a} {t : Tm Δ a}
    (hs : Fresh k s) (c : Clean k (g j₀)) (lt : Long t) (ht : Fresh m t)
    (same : ∀ j, SameFunctions (frame t) (g j₀) (g j))
    (l : ∀ j {i} (x : Var Γ (.atom i)), Long (g j x)) :
    Conv (sub (combine m j₀ g) s) t ↔ ∀ j, Conv (sub (g j) s) t := by
  have hz : SameFunctions (frame t) (g j₀) (combine m j₀ g) := fun _ => rfl
  rw [← filled hs c hz,common_test j₀ (recover_combine m k j₀ g)
    (fun j => normal_recover (l j)) (normal_recover (combine_long j₀ l)) _ lt ht]
  exact forall_congr' (fun j => filled hs c (same j))

end Matching.Pieces
