import ScanEffective

namespace Matching.Scan

variable {Γ Δ : Ctx}

/-- A syntactic restriction on the input only. -/
def One : Ty → Prop
  | .atom i => i = 0
  | a ⇒ b => One a ∧ One b

def Simple : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, a, .var _ => One a
  | _, a, .con i => (a,i) = (O,0) ∨ (a,i) = (D,1) ∨ (a,i) = (P,2)
  | _, _, .app f x => Simple f ∧ Simple x
  | _, _, @Tm.lam a _ _ t => One a ∧ Simple t

def Fifth (p : Problem) :=
  (∃ x, p.unknowns = [x] ∧ x.order = 5 ∧ One x) ∧
  p.result = O ∧ Simple p.lhs ∧ Simple p.rhs

theorem mono_one (a : GT) : One (mono a) := by
  induction a with
  | o => rfl
  | arr _ _ l r => exact ⟨l,r⟩

theorem simple_put {a : GT} {g : List GT} (t : GTm g a) : Simple (put t) := by
  induction t with
  | var => exact mono_one _
  | a => exact .inl rfl
  | c => exact .inr (.inl rfl)
  | app _ _ l r => exact ⟨l,r⟩
  | lam _ ih => exact ⟨mono_one _,ih⟩

theorem simple_ren {a : Ty} (t : Tm Γ a) (ρ : Ren Γ Δ) :
    Simple (ren ρ t) ↔ Simple t := by
  induction t generalizing Δ with
  | var | con => rfl
  | app _ _ l r => exact and_congr (l ρ) (r ρ)
  | lam _ ih => exact and_congr Iff.rfl (ih _)

theorem simple_move {a : Ty} (t : Tm [] a) (h : Simple t) : Simple (sub (empty (Δ := Γ)) t) := by
  let ρ : Ren [] Γ := fun x => nomatch x
  have e := (simple_ren t ρ).mpr h
  rw [← sub_id (ren ρ t),sub_ren,empty_unique (fun x => vars (ρ x)) empty] at e
  exact e

theorem simple_pair {x y : Tm Γ O} (l : Simple x) (r : Simple y) : Simple (pair x y) :=
  ⟨⟨.inr (.inr rfl),l⟩,r⟩

theorem simple_rows {ts : List GT} (rs : List (HOM.Row ts)) :
    Simple (left (rs.map item)) ∧ Simple (right (rs.map item)) := by
  induction rs with
  | nil => exact ⟨.inl rfl,.inl rfl⟩
  | cons r rs ih =>
    have x := simple_put (HOM.Surface.left r)
    have y := simple_put (HOM.Surface.right r)
    exact ⟨simple_pair (simple_pair x (simple_move _ y)) ih.1,simple_pair (simple_pair y y) ih.2⟩

theorem fifth (m : HOM.Matching) : Fifth (compile m) :=
  ⟨⟨_,rfl,(degree _).trans m.fifth,mono_one _⟩,rfl,simple_rows m.equations⟩

end Matching.Scan
