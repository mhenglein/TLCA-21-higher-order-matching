import CallbackCold

namespace Matching.Callback

/-- Test on fixed unmarked arguments at any extension of the available names. -/
def Static (E : List Nat) : (a : Ty) → Nat → Family a → Prop
  | .atom i, d, x => Strong E (.atom i) d x
  | a ⇒ b, d, f => (∀ j, Real (a ⇒ b) d (f j)) ∧
      ∀ n, d ≤ n → ∀ x : Point a, Real a n x → Cold a x →
        Static E b n (fun j => ap (f j) x)

def Trusted (d : Nat) (a : Ty) (x : Point a) :=
  ∀ E : List Nat, Strong E a d (fun _ => x)

variable {E : List Nat} {d n i k : Nat} {a b : Ty} {x : Family a} {u : Point a}

theorem Static.real (h : Static E a d x) (j : Mode) : Real a d (x j) := by
  cases a with
  | atom => exact h.real j
  | arr => exact h.1 j

theorem Static.more (h : Static E a d x) (p : d ≤ n) : Static E a n x := by
  cases a with
  | atom => exact Strong.more h p
  | arr => exact ⟨fun j => (h.1 j).more p,fun _ l => h.2 _ (Nat.le_trans p l)⟩

theorem static_const (p : Real a d u) : Static E a d (fun _ => u) := by
  induction a generalizing d with
  | atom => exact at_ground p
  | arr _ _ _ ih => exact ⟨fun _ => p,fun _ le _ g _ => ih ((p.more le).apply g)⟩

theorem Trusted.real (h : Trusted d a u) : Real a d u := (h []).real none
theorem Trusted.more (h : Trusted d a u) (l : d ≤ n) : Trusted n a u :=
  fun E => (h E).more l

theorem Trusted.apply {f : Point (a ⇒ b)} (h : Trusted d (a ⇒ b) f) (g : Trusted d a u) :
    Trusted d b (ap f u) := fun E => (h E).apply (g E)

theorem trusted_names (d : Nat) (t : Tm Γ a) (c : Bool) : Trusted d a (value c (names c) t) :=
  fun E => pass E d c t

theorem Static.tests {m : Callbacks} (h : Static E (K i) d m) : Tests i d m :=
  Three.tests ⟨h.1,
    (Strong.safe (h.2 _ (Nat.le_succ _) _ (real_reset (real_dot _ (Nat.lt_succ_self _)))
      (cold_reset (cold_dot _ _)))).2,
    (Strong.safe (h.2 _ (Nat.le_refl _) _ (real_id _ _) (cold_id _))).2,
    (Strong.safe (h.2 _ (Nat.le_succ _) _ (real_fresh _ (Nat.lt_succ_self _)) (cold_fresh _ _))).2⟩

def cross (f : Point (a ⇒ b ⇒ c)) (u : Point b) : Point (a ⇒ c) :=
  ⟨fun t => f.1 t u.1,fun s t => f.2 s t (u.2 s)⟩

theorem real_cross {f : Point (a ⇒ b ⇒ c)} {z : Point b}
    (h : Real (a ⇒ b ⇒ c) d f) (p : Real b d z) : Real (a ⇒ c) d (cross f z) := by
  constructor
  · intro w g x y r
    have k := h.natural w g x y r
    rw [Lift] at k
    exact k _ _ (p.natural _ g)
  · exact fun n le _ r => ((h.more le).apply r).apply (p.more le)

theorem static_cross {f : Family (a ⇒ b ⇒ c)} {z : Point b}
    (h : Static E (a ⇒ b ⇒ c) d f) (p : Real b d z) (q : Cold b z) :
    Static E (a ⇒ c) d (fun j => cross (f j) z) :=
  ⟨fun j => real_cross (h.real j) p,
    fun n le t r e => (h.2 n le t r e).2 _ (Nat.le_refl _) _ (p.more le) q⟩

end Matching.Callback
