import AdvQueuePack

/-! The same straight-line plan is used in every interpretation.
In particular, there is no conditional jump on a colour. -/
namespace Matching.Adversary.Queue

open Colours (P Hue Pattern Checked Picks)

inductive Plan : Nat → Type where
  | stop {n} : Plan n
  | write {n} (b : Bool) (w : Plan (n+1)) : Plan n
  | read {n} (j : Fin n) (w : Plan n) : Plan n

inductive Represents : {n : Nat} → Script n → Plan n → Prop where
  | stop {n} : Represents (n := n) .stop .stop
  | write {n} {w : Script (n+1)} {p : Plan (n+1)} (b : Bool) :
      Represents w p → Represents (.write b w) (.write b p)
  | read {n} {w : Script n} {p : Plan n} {t : Tm (Colours.Scope n) P} {j : Fin n} :
      Checked t → Picks t j → Represents w p → Represents (.read t w) (.read j p)

variable {n : Nat}

def literal : {n : Nat} → Plan n → Script n
  | _, .stop => .stop
  | _, .read j w => .read (.var (Colours.slot j)) (literal w)
  | _, .write b w => .write b (literal w)

theorem realizes (p : Plan n) : Represents (literal p) p := by
  induction p with
  | stop => exact .stop
  | write b _ ih => exact .write b ih
  | read j _ ih =>
    apply Represents.read (Colours.works j) _ ih
    intro u
    rw [Colours.slot_read]
    exact Colours.singleton (u j)

theorem valid {w : Script n} {p : Plan n} (r : Represents w p) : healthy w := by
  induction r with
  | stop => trivial
  | write _ _ ih => exact ih
  | read h _ _ ih => exact ⟨h,ih⟩

theorem extract (w : Script n) (h : healthy w) : ∃ p, Represents w p := by
  induction w with
  | stop => exact ⟨_,.stop⟩
  | write b _ ih =>
    obtain ⟨p,q⟩ := ih h
    exact ⟨_,.write b q⟩
  | read t _ ih =>
    obtain ⟨j,r⟩ := Colours.choose_input t h.1
    obtain ⟨p,q⟩ := ih h.2
    exact ⟨_,.read h.1 r q⟩

structure Game (α : Type) where
  start : α
  ok : α → Bool
  put : α → Bool → Bool → Hue × α
  get : α → Hue → α

variable {α : Type}

def wins (g : Game α) : {n : Nat} → Plan n → α → Pattern n → Prop
  | _, .stop, s, _ => g.ok s = true
  | _, .write b w, s, u => ∀ d : Bool,
      wins g w (g.put s b d).2 (extendBy (g.put s b d).1 u)
  | _, .read j w, s, u => wins g w (g.get s (u j)) u

def won (g : Game α) (p : Plan 0) := wins g p g.start Fin.elim0

end Matching.Adversary.Queue
