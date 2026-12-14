import ProfileHead

/-! Combine rigid-layer pruning with the independent mask on leading
parameters. Parameters bound later keep the original role discipline. -/
namespace Matching.Profile

open Visibility (weight allowed next arity fixed prune Roles more)
open Ground (expense)

def Funded (r : Nat → Nat) (q : Bool) : {a : Ty} → Action a → Prop
  | a, .keep => q = false → allowed (countFunctions r) false a
  | _, .drop _ _ => q = false

def Context (P : Problem) (r : Nat → Nat) {Γ : Ctx} (s : Roles Γ) (p : Labels Γ) :=
  Γ ⊆ P.palette ∧ ∀ {a} (x : Var Γ a), Funded r (s x) (p x)

variable {P : Problem} {r : Nat → Nat} {L : List Nat} {k j d : Nat} {a b : Ty}
    {Γ : Ctx} {q : Bool} {s : Roles Γ} {p : Labels Γ}

theorem enter {u : Action a} (c : Context P r s p) (m : a ∈ P.palette) (w : Funded r q u) :
    Context P r (more s q) (add p u) := by
  constructor
  · intro _ h
    rcases List.mem_cons.mp h with rfl | t
    · exact m
    · exact c.1 t
  · intro _ x
    cases x with
    | vz => exact w
    | vs i => exact c.2 i

theorem source (c : Context P r s p) (x : Var Γ a) :
    Paid P r L k j d Γ (s x) (emit (enable L) d (p x) x) := by
  have w := c.2 x
  dsimp only at w
  cases e : p x with
  | keep =>
    rw [e] at w
    exact .ordinary (c.1 x.mem) w ⟨_,.refl _,.var _,trivial,Nat.zero_le _⟩
  | drop i z =>
    rw [e] at w
    change s x = false at w
    rw [w]
    exact .special i z x (c.1 x.mem)

theorem lambda {t : Tm (a :: Γ) b}
    (h : Small P.alphabet (n + weight (countFunctions r) b) t) :
    Small P.alphabet (n + weight (countFunctions r) (a ⇒ b)) (.lam t) := by
  apply h.lam.weaken
  simp only [weight,arity,countFunctions,Ty.result]
  omega

abbrev Due (P : Problem) (r : Nat → Nat) (L : List Nat) (k j d : Nat)
    (s : Roles Γ) (p : Labels Γ) (t : Tm Γ a) :=
  Paid P r L k j d Γ (fixed s t) (change (enable L) p d (prune (some k) s false j t).2)

abbrev Saved (P : Problem) (r : Nat → Nat) (L : List Nat) (k j d : Nat)
    (s : Roles Γ) (p : Labels Γ) (q : Bool) (t : Tm Γ a) :=
  Small P.alphabet (fuel P r L k j d + weight (countFunctions r) a)
    (change (enable L) p d (prune (some k) s q j t).1)

theorem stop {i : Nat} {t : Tm Γ (.atom i)} (h : Head t) (q : Bool) (le : j ≤ k)
    (step : next j (fixed s t) ≤ k → Due P r L k j d s p t) :
    Saved P r L k j d s p q t := by
  unfold Saved
  rw [Visibility.at_base h]
  split
  · exact ⟨_,.refl _,.base (.con _),Or.inr ⟨_,rfl,rfl⟩,Nat.zero_le _⟩
  · next ne =>
    apply Paid.base (q := fixed s t)
    apply step
    unfold next
    split
    · next yes =>
      have bad : k ≠ j := fun eq => ne ⟨yes,congrArg some eq⟩
      omega
    · exact le

theorem bound (L : List Nat) (k : Nat) (t : Tm Γ a) (s : Roles Γ) (p : Labels Γ)
    (c : Context P r s p) (g : Uses P.alphabet t) (j d : Nat) :
    (Long t → a ∈ P.palette → ∀ q : Bool, (q = false → allowed (countFunctions r) true a) →
      j ≤ k → Saved P r L k j d s p q t) ∧
    (Head t → Ty.atom a.result ∈ P.palette →
      next j (fixed s t) ≤ k → Due P r L k j d s p t) := by
  induction t generalizing j d with
  | @var Γ a x =>
    have step : next j (fixed s (.var x)) ≤ k → Due P r L k j d s p (.var x) :=
      fun _ => source c x
    refine ⟨?_,fun _ _ => step⟩
    intro l _ q _ le
    cases l with
    | base h => exact stop h q le step
  | @con Γ a i =>
    have step : Ty.atom a.result ∈ P.palette → next j true ≤ k →
        Due P r L k j d s p (.con i : Tm Γ a) := fun m _ =>
      .ordinary (palette_symbol g m) (by simp [fixed]) ⟨_,.refl _,.con _,g,Nat.zero_le _⟩
    refine ⟨?_,fun _ => step⟩
    intro l m q _ le
    cases l with
    | base h => exact stop h q le (step (result_mem m))
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro l m q h le
    cases l with
    | lam lt =>
      obtain ⟨u,v⟩ := palette_closed m
      have f : Funded r q (.keep (a := a)) := fun e => (h e).1
      exact lambda (P := P) ((ih _ _ (enter c u f) g j d).1 lt v q (fun e => (h e).2) le)
  | @app Γ a b f t ihf iht =>
    have step : Head (.app f t) → Ty.atom b.result ∈ P.palette →
        next j (fixed s f) ≤ k → Due P r L k j d s p (.app f t) := by
      intro h m le
      cases h with
      | app hf ht =>
        have w := (ihf s p c g.1 j d).2 hf m le
        exact w.app le (fun u v => (iht s p c g.2 _ (d+1)).1 ht u _ v le)
    refine ⟨?_,step⟩
    intro l m q _ le
    cases l with
    | base h => exact stop h q le (step h (result_mem m))

end Matching.Profile
