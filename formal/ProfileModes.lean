import ProfileCode

/-! Each query of the generated subdomain has a support, including
queries which repeat an argument or test the same term at other slots. -/
namespace Matching.Profile

open CallDemand (Query ask queries)
open CallCode
open Visibility (heads)

def Supplied (F : Frame) : (a : Ty) → Query F a → Prop
  | .atom _, _ => True
  | .arr a b, q => Real F a q.1 ∧ Supplied F b q.2

def Covers (D : Closed) (F : Frame) (a : Ty) (v : Family F a) :=
  ∀ q : Query F a, Supplied F a q → ∀ c, D.test a.result (slot F a q) c →
    ask F a (v full) q = some c →
    ∃ L : List Nat, L.length ≤ heads c ∧ ∀ m, Keeps m L → ask F a (v m) q = some c

variable {Γ : Ctx} {a : Ty} {F : Frame} {D : Closed} {A : Scheme}

theorem safe_calls {v : Family F a} (h : Safe D F a v) : Covers D F a v := by
  induction a with
  | atom => exact fun q _ => h q
  | arr a b _ ih =>
    intro q r
    exact ih (h (fun _ => q.1) (fun _ => r.1) (stable r.1 D)) q.2 r.2

theorem prepared (t : Tm Γ a) (e : Assignment F.Base Γ) (r : In F e) (p : Labels Γ)
    (w : ∀ {a} (x : Var Γ a), Permitted D (p x))
    (ok : ∀ b, Permitted D (A b)) :
    Covers D F a (fun m => eval F.interp e (prepare A m p t)) := by
  induction t with
  | @lam a Γ b u ih =>
    intro q h
    apply ih (extend q.1 e) (cons r h.1) (add p (A a)) _ q.2 h.2
    intro _ j
    cases j with
    | vz => exact ok _
    | vs x => exact w x
  | var | app | con =>
    simp only [prepare]
    exact safe_calls (changes _ 0 (fun _ => e) (fun _ => r) p (static e r p w))

theorem trimmed (t : Tm [] a) (ok : ∀ b, Permitted D (A b)) :
    Covers D F a (fun m => F.denote (trim A m t)) :=
  prepared t F.env (fun _ => .symbol _ _) initial (fun i => nomatch i) ok

theorem present {q : Query F a} {v : F.Value a} {c : Code} (e : ask F a v q = some c) :
    q ∈ queries F a ∧ c ∈ F.pool := by
  induction a with
  | atom i =>
    change F.read v q = some c at e
    unfold Frame.read at e
    split at e
    · next h =>
      obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨List.mem_range.mpr h,x.property⟩
    · cases e
  | arr a b _ ih =>
    obtain ⟨m,r⟩ := ih (v := v q.1) (q := q.2) e
    exact ⟨List.mem_flatMap.mpr ⟨q.1,(F.table a).covers _,
      List.mem_map.mpr ⟨q.2,m,rfl⟩⟩,r⟩

theorem all_kept {u v : F.Value a}
    (p : ∀ q : Query F a, Supplied F a q → ∀ c, D.test a.result (slot F a q) c →
      ask F a u q = some c → ask F a v q = some c) :
    SameArgs D F a u v := by
  induction a with
  | atom => exact fun n => p n trivial
  | arr a b _ ih =>
    intro x h
    exact ih (fun q w => p (x,q) ⟨h,w⟩)

theorem trans {b : Ty} {w z g : F.Value b} (h : Rel F (CarriesAll F D) b w z)
    (v : Rel F (CarriesAll F D) b z g) : Rel F (CarriesAll F D) b w g := by
  induction b with
  | atom => exact fun n c d e => v n c d (h n c d e)
  | arr a b _ k =>
    intro x y hx hy e
    exact k (h _ _ hx hy e) (v _ _ hy hy (hy.self (direct F D).fixed))

theorem diagonal {u v : F.Value a} (r : Real F a u) (s : Real F a v)
    (p : SameArgs D F a u v) : Rel F (CarriesAll F D) a u v := by
  induction a with
  | atom => exact p
  | arr a b _ ih =>
    intro x y hx hy t
    have q := r.self (direct F D).fixed x y hx hy t
    exact trans q (ih (r.ap hy) (s.ap hy) (p _ hy))

end Matching.Profile
