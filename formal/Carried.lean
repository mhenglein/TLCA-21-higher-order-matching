import StretchWidth

/-! How much does each reset add to the old part of the free set? -/
namespace Matching.StretchWidth
open Visibility Live

def starts (m : Mark) (n : Nat) := m.getD n ≤ n

def block : Ty → Nat
  | .atom _ => 0
  | a ⇒ b => Ground.charge a + block b

def skip : Mark → Ty → Nat
  | none, a => block a
  | some _, _ => 0

variable {Γ : Ctx} {a b : Ty} {m : Mark}

theorem outside (t : Tm Γ a) : old none t = width t := by
  simp [old,width,before,fresh]

theorem starts_more (e : starts m Γ.length) : starts m (a :: Γ).length := by
  cases m with
  | none => exact Nat.le_refl _
  | some _ => exact Nat.le_succ_of_le e

theorem starts_arg (e : starts m Γ.length) (r : Roles Γ) (f : Tm Γ (a ⇒ b)) :
    starts (enter r m f) Γ.length := by
  rw [enter]
  split
  · exact Nat.le_refl _
  · exact e

theorem older (t : Tm (a :: Γ) b) :
    width t ≤ width (.lam t) + Ground.charge a := by
  have prior : ∀ j ∈ active t, j < Γ.length → j ∈ active (.lam t) := by
    intro j h l
    apply mem.mpr
    rw [refs]
    exact List.mem_filter.mpr ⟨mem.mp h,decide_eq_true l⟩
  cases a with
  | atom =>
    apply (unique t).length_le_of_subset
    intro j h
    apply prior j h
    obtain ⟨_,_,x,rfl⟩ := owner (mem.mp h)
    cases x with
    | vs x => exact x.lt
  | arr x y =>
    change (active t).length ≤ (Γ.length :: active (.lam t)).length
    apply (unique t).length_le_of_subset
    intro j h
    have le := in_scope (mem.mp h)
    simp only [List.length_cons] at le
    by_cases z : j = Γ.length
    · exact List.mem_cons.mpr (.inl z)
    · exact List.mem_cons_of_mem _ (prior j h (by omega))

theorem old_lam (t : Tm (a :: Γ) b) (e : starts m Γ.length) :
    old m t + skip m b ≤ old m (.lam t) + skip m (a ⇒ b) := by
  cases m with
  | none =>
    rw [outside,outside,skip,skip,block,← Nat.add_assoc]
    exact Nat.add_le_add_right (older t) _
  | some d =>
    change d ≤ Γ.length at e
    simp only [skip,Nat.add_zero,old]
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (unique t))
    intro j h
    obtain ⟨p,u⟩ := List.mem_filter.mp h
    refine List.mem_filter.mpr ⟨mem.mpr ?_,u⟩
    simp only [before,fresh,Bool.not_eq_true',decide_eq_false_iff_not] at u
    rw [refs]
    exact List.mem_filter.mpr ⟨mem.mp p,decide_eq_true (by omega)⟩

theorem old_left (m : Mark) (f : Tm Γ (a ⇒ b)) (t : Tm Γ a) :
    old m f ≤ old m (.app f t) := by
  apply filtered
  rw [refs]
  exact fun _ v => List.mem_append_left _ v

theorem old_right (m : Mark) (f : Tm Γ (a ⇒ b)) (t : Tm Γ a) :
    old (some (m.getD Γ.length)) t ≤ old m (.app f t) := by
  have le : old m t ≤ old m (.app f t) := by
    apply filtered
    rw [refs]
    exact fun _ v => List.mem_append_right _ v
  apply Nat.le_trans _ le
  cases m with
  | none =>
    rw [outside]
    exact List.length_filter_le _ _
  | some _ => exact Nat.le_refl _

theorem old_reset {k : Nat} {r : Roles Γ} {q : Bool} {f : Tm Γ (a ⇒ b)} {t : Tm Γ a}
    (h : Local k r q m (.app f t)) : old none t ≤ old m (.app f t) + k := by
  rw [outside]
  apply Nat.le_trans _ (root_bound h)
  apply (unique t).length_le_of_subset
  intro j e
  apply mem.mpr
  rw [refs]
  exact List.mem_append_right _ (mem.mp e)

end Matching.StretchWidth
