import LoftPath

namespace Matching.Loft.Rank

/-- Ground slots can have any sort. An operation takes a single
operand and has the same result sort as the operand and callback. -/
def slots (i : Nat) : Ty → Bool
  | .atom j => decide (j = i)
  | .atom _ ⇒ a => slots i a
  | (b ⇒ .atom j) ⇒ a => decide (j = i) && decide (b.result = i) && slots i a
  | (_ ⇒ _ ⇒ _) ⇒ _ => false

def top : Ty → Bool
  | a ⇒ .atom i => slots i a && gate a
  | _ => false

def accepts (a : Ty) := decide (a.order ≤ 3) || top a

/-- True at a variable head, false at an argument opened by lambdas. -/
def check (head : Bool) : Ty → Bool
  | .atom _ => true
  | a ⇒ b => (!head || accepts (a ⇒ b)) && check (!head) a && check head b

/-- Constants impose the check only under their arguments. -/
def arguments : Ty → Bool
  | .atom _ => true
  | a ⇒ b => check false a && arguments b

variable {a b : Ty} {i : Nat} {q : Bool}

theorem slots_iff : slots i a = true ↔ ∃ k, Nonempty (Slots i a k) := by
  constructor
  · induction a with
    | atom j =>
      intro h
      obtain rfl := of_decide_eq_true (show decide (j = i) = true from h)
      exact ⟨_,⟨.stop _⟩⟩
    | arr b a _ ih =>
      cases b with
      | atom j =>
        intro h
        obtain ⟨_,⟨s⟩⟩ := ih h
        exact ⟨_,⟨.leaf j s⟩⟩
      | arr b t =>
        cases t with
        | arr => intro h; cases h
        | atom j =>
          intro h
          simp only [slots,Bool.and_eq_true,decide_eq_true_eq] at h
          obtain ⟨⟨rfl,e⟩,v⟩ := h
          subst j
          obtain ⟨_,⟨s⟩⟩ := ih v
          exact ⟨_,⟨.op b s⟩⟩
  · rintro ⟨_,⟨s⟩⟩
    induction s with
    | stop => simp [slots]
    | leaf _ _ ih => exact ih
    | op _ _ ih => simp [slots,ih]

theorem check_arr : check q (a ⇒ b) = true ↔
    (q = true → accepts (a ⇒ b) = true) ∧ check (!q) a = true ∧ check q b = true := by
  cases q <;> simp [check,and_assoc]

theorem checked (h : check true a = true) (r : 3 < a.order) : top a = true := by
  cases a with
  | atom => exact False.elim (Nat.not_lt_of_le (Nat.le_add_right 1 2) r)
  | arr =>
    exact ((Bool.or_eq_true _ _).mp ((check_arr.mp h).1 rfl)).resolve_left
      (fun e => Nat.not_le_of_lt r (of_decide_eq_true e))

theorem arguments_of_head (p : check true a = true) : arguments a = true := by
  induction a with
  | atom => rfl
  | arr a b _ ih =>
    obtain ⟨_,h,q⟩ := check_arr.mp p
    exact (Bool.and_eq_true _ _).mpr ⟨h,ih q⟩

end Matching.Loft.Rank
