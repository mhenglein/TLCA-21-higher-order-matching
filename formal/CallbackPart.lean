import CallbackRates

namespace Matching.Callback

def Spec (e : Env Γ) : {a : Ty} → Label Γ a → Point a → Prop
  | _, .low _, _ => True
  | a, .rigid _, v => ∃ z, v = up a false z
  | _, .bank (i := i) (m := m) g, v =>
      ∃ Δ : Ctx, ∃ t : Tm Δ (H i (m+1)), v = value false (names false) t ∧
        loadG e g = gates (host (i := i) v)

structure Input (B : Labels Γ) (d : Nat) (e : Env Γ) : Prop where
  valid : ∀ {a} (j : Var Γ a), Trusted d a (e j)
  fresh : ∀ {a} (j : Var Γ a), Cold a (e j)
  spec : ∀ {a} (j : Var Γ a), Spec e (B j) (e j)

variable {Γ : Ctx} {a b : Ty} {B : Labels Γ} {e : Env Γ} {d n : Nat}
  {u : Point a} {v : Point b} {l : Label (a :: Γ) a} {s : Label Γ b}

theorem Input.real (h : Input B d e) : Ready d e := fun j => (h.valid j).real

theorem Input.more (h : Input B d e) (le : d ≤ n) : Input B n e :=
  ⟨fun j => (h.valid j).more le,h.fresh,h.spec⟩

theorem Input.trust (h : Input B d e) (t : Tm Γ a) : Trusted d a (value false e t) :=
  fun E => through (e := fun _ => e) (fun j => h.valid j E) false t

theorem Input.cold (h : Input B d e) (t : Tm Γ a) : Cold a (value false e t) :=
  cold_value h.fresh _

theorem spec_weak (p : Spec e s v) (u : Point a) :
    Spec (extendBy u e) s.shifted v := by cases s <;> exact p

theorem Input.enter (h : Input B d e) (q : Trusted d a u) (c : Cold a u)
    (p : Spec (extendBy u e) l u) : Input (stackL B l) d (extendBy u e) := by
  constructor <;> intro _ j
  · cases j with
    | vz => exact q
    | vs i => exact h.valid i
  · cases j with
    | vz => exact c
    | vs i => exact h.fresh i
  · cases j with
    | vz => exact p
    | vs i => exact spec_weak (h.spec i) u

theorem new_valid (d : Nat) (a : Ty) : Trusted (d+1) a (new a d) :=
  fun E => (strong_view E _).1 _ _ _ (at_ground (real_dot _ (Nat.lt_succ_self _)))

theorem new_cold (d : Nat) (a : Ty) : Cold a (new a d) :=
  (twin_view a).1 false _ _ rfl

theorem Input.under (h : Input B d e) (a : Ty) :
    Input (stackL B (.rigid a)) (d+1) (extendBy (new a d) e) :=
  (h.more (Nat.le_succ _)).enter (new_valid d a) (new_cold d a) ⟨_,rfl⟩

end Matching.Callback
