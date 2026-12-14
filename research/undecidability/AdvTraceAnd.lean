import AdvTraceCount
import AdvColourCode

/-! With a single bank of switches, two endpoint tests characterize
conjunctions exactly. The full polynomial theorem applies even when
the result is unbounded. -/
namespace Matching.Adversary.Trace

open Trim
open Powers (numeral recognize)
variable {Γ : Ctx} {J : Type} {n : Nat}

theorem off_iff (p : List J) : p.all off = true ↔ p = [] := by
  cases p <;> simp [off]

theorem hit_pair (ps : List (List J)) (a : hits off ps = 1) (b : hits on ps = 2) :
    ∃ p : List J, p ≠ [] ∧ ∀ s, hits s ps = if p.all s then 2 else 1 := by
  rw [hits_on] at b
  rcases ps with _|⟨p,_|⟨q,_|⟨_,_⟩⟩⟩ <;> simp at b
  cases h : p.all off <;> cases k : q.all off <;> simp [hits,h,k] at a
  · obtain rfl := (off_iff _).mp k
    refine ⟨p,fun r => ?_,fun s => ?_⟩
    · subst p; cases h
    · cases e : p.all s <;> simp [hits,e]
  · obtain rfl := (off_iff _).mp h
    refine ⟨q,fun r => ?_,fun s => ?_⟩
    · subst q; cases k
    · cases e : q.all s <;> simp [hits,List.countP_cons,e]

theorem conjunctive (σ : Bits J → Sub Γ []) (h : Supply σ) (v : Tm Γ C)
    (a : Conv (sub (σ off) v) one) (b : Conv (sub (σ on) v) two) :
    ∃ p : List J, p ≠ [] ∧ ∀ s, Conv (sub (σ s) v) (scale (p.all s)) := by
  rcases polynomial σ h v with e|⟨ps,k⟩
  · cases ((e off).symm.trans ((recognize (n := 1)).mpr a))
  have l : hits off ps = 1 :=
    Option.some.inj ((recognize.mpr (k off)).symm.trans (recognize.mpr a))
  have u : hits on ps = 2 :=
    Option.some.inj ((recognize.mpr (k on)).symm.trans (recognize.mpr b))
  obtain ⟨p,d,f⟩ := hit_pair ps l u
  refine ⟨p,d,fun s => ?_⟩
  have w := k s
  rw [f] at w
  cases r : p.all s <;> rw [r] at w <;> exact w

def Bank : Nat → Ctx
  | 0 => []
  | n+1 => A :: Bank n

def assign : {n : Nat} → Bits (Fin n) → Sub (Bank n) []
  | 0, _ => empty
  | n+1, s => push (choose 0 s) (assign (n := n) (fun i => s i.succ))

theorem bank_safe {a : Ty} (i : Var (Bank n) a) :
    ∃ j : Fin n, a = A ∧ ∀ s, HEq (assign s i) (choose j s) := by
  induction n with
  | zero => cases i
  | succ n ih =>
    cases i with
    | vz => exact ⟨0,rfl,fun _ => HEq.rfl⟩
    | vs i =>
      obtain ⟨j,e,p⟩ := ih i
      exact ⟨j.succ,e,fun s => p (fun i => s i.succ)⟩

theorem bank_supply (n : Nat) : Supply (assign (n := n)) := by
  intro a i
  obtain ⟨j,rfl,p⟩ := bank_safe i
  have q : (fun s => assign s i) = fun s => choose j s :=
    funext fun s => eq_of_heq (p s)
  have e (s) : assign s i = choose j s := congrFun q s
  simp only [e]
  exact switch_good j

theorem single_bank (v : Tm (Bank n) C)
    (a : Conv (sub (assign off) v) one) (b : Conv (sub (assign on) v) two) :
    ∃ p : List (Fin n), p ≠ [] ∧ ∀ s, Conv (sub (assign s) v) (scale (p.all s)) :=
  conjunctive _ (bank_supply n) v a b

end Matching.Adversary.Trace
