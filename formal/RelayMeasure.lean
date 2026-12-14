import RelayPositive

/-! With both switches on every head is visible exactly once.
The length of the print is the head count of the quoted term. -/
namespace Matching.Relay

open Profile (Labels full)
open Visibility (heads)

def Sized (v : Cell) := ∃ c, v.1 = some c ∧ ∀ n, c.size = heads (v.2 n)

def Counts : (a : Ty) → Point a → Prop
  | .atom _, v => Sized v
  | .arr a b, f => ∀ v, Counts a v → Counts b (applyAt f v)

variable {Γ Δ : Ctx} {a b : Ty}

theorem Sized.attach {x y : Cell} (h : Sized x) (q : Sized y) (a : Ty) :
    Sized (Relay.attach x a y) := by
  obtain ⟨c,e,k⟩ := h
  obtain ⟨u,r,w⟩ := q
  refine ⟨c.join u,?_,?_⟩
  · simp [Relay.attach,e,r,combine]
  · intro n
    rw [Print.size_join,k n,w n]; rfl

theorem Sized.wrap {s : Nat → Cell} (p : SameInk s) (h : ∀ n, Sized (s n)) :
    Sized (Relay.wrap s) := by
  obtain ⟨c,e,_⟩ := h 0
  refine ⟨c,e,?_⟩
  intro n
  obtain ⟨v,u,r⟩ := h n
  rw [p n,e] at u
  cases u
  exact r (n+1)

theorem counts_view (a : Ty) : (∀ v, Counts a v → Sized (down a v)) ∧
    (∀ s, Sized s → Counts a (up a s)) := by
  induction a with
  | atom => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b ha hb =>
    constructor
    · intro v h
      rw [down_apply]
      apply Sized.wrap (fun _ => rfl)
      intro n
      exact hb.1 _ (h _ (ha.2 _ ⟨_,rfl,fun _ => rfl⟩))
    · intro s h v q
      exact hb.2 _ (h.attach (ha.1 _ q) a)

theorem counted (t : Tm Γ a) (e : Staff Γ) (d : Nat)
    (h : ∀ {b} (x : Var Γ b) k, Counts b (e x k)) :
    Counts a (draw (on symbols id) e d t) := by
  induction t generalizing d with
  | var j => exact h _ _
  | con j => exact (counts_view _).2 (_,fun _ => .con j) ⟨_,rfl,fun _ => rfl⟩
  | app f x ih q =>
    have y := ih e d h
    rw [Counts] at y
    exact y _ (q e (d+1) h)
  | lam t ih =>
    intro v k
    rw [draw_lam]
    apply ih
    intro _ x j
    cases x with
    | vz => exact k
    | vs x => exact h x j

theorem unmarked (d : Nat) (w : Profile.Action a) (t : Tm Γ a) :
    Counts a (entry full full d w t id) := by
  have h : Counts a (inkTerm t id) :=
    counted t (atInk names id) 0
      (fun x _ => (counts_view _).2 (_,fun _ => .var x.level) ⟨_,rfl,fun _ => rfl⟩)
  cases w <;> exact h

theorem total_count (p : Labels Γ) (σ : Sub Γ Δ) (t : Tm Γ a) :
    Counts a (body p σ t full full) :=
  counted t (atInk (board p σ full full) id) 0 (fun _ _ => unmarked _ _ _)

theorem ground {i : Nat} (p : Labels Γ) (σ : Sub Γ Δ) (t : Tm Γ (.atom i)) :
    ∃ L : List Nat, L.length < 2 * heads (nf (sub σ t)) ∧
      ∀ m, Profile.Keeps m L → Conv (sub σ t) (sub σ (Profile.change m p 0 t)) := by
  obtain ⟨c,e,r⟩ := total_count p σ t
  obtain ⟨L,l,q⟩ := support p σ t e
  have f := code p σ t full
  rw [Profile.keep_all] at f
  rw [r Δ.length,f] at l
  refine ⟨L,l,?_⟩
  intro m h
  apply conv_iff.mpr
  have eq := code p σ t m
  rw [q m h,f] at eq
  exact congrFun eq Δ.length

end Matching.Relay
