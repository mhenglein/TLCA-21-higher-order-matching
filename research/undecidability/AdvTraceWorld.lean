import AdvTraceSplice

/-! Kripke semantics with independent unary letters and endpoints.
The endpoint may be black. Letters act by arbitrary unary functions,
so a fresh one can be instantiated by a constant function too. -/
namespace Matching.Adversary.Trace

open Trim
open Powers (Model dark black)

abbrev Tape := Nat → Base
abbrev Reindex := Nat → Nat
abbrev Family (J : Type) (a : Ty) := Bits J → Ops → Tape → Model a

variable {J : Type} {Γ : Ctx} {a b : Ty}

def endAt (i : Option Nat) (t : Tape) : Base := i.bind t

def Ground (v : Family J o) :=
  ∃ (w : Word J) (i : Option Nat), Fine w ∧ ∀ s e t, v s e t = emit s e w (endAt i t)

def Good : (a : Ty) → Family J a → Prop
  | .atom _, v => Ground v
  | .arr a b, f => ∀ (ρ τ : Reindex) (v : Family J a), Good a v →
      Good b (fun s e t => f s (e ∘ ρ) (t ∘ τ) (v s e t))

theorem end_rename (i : Option Nat) (t : Tape) (τ : Reindex) :
    endAt i (t ∘ τ) = endAt (i.map τ) t := by cases i <;> rfl

theorem rename_word (w : Word J) (s : Bits J) (e : Ops) (ρ : Reindex) (x : Base) :
    emit s e (replaceLetters (fun i => .letter (ρ i)) w) x = emit s (e ∘ ρ) w x := by
  rw [emit_replace]
  rfl

theorem Good.rename {v : Family J a} (h : Good a v) (ρ τ : Reindex) :
    Good a (fun s e t => v s (e ∘ ρ) (t ∘ τ)) := by
  cases a with
  | atom =>
    obtain ⟨w,i,p,q⟩ := h
    refine ⟨_,i.map τ,p.replace (fun j => .letter (ρ j)) (fun _ => .letter _),?_⟩
    intro s e t
    apply (q s (e ∘ ρ) (t ∘ τ)).trans
    rw [rename_word,end_rename]
  | arr => exact fun σ υ => h (σ ∘ ρ) (υ ∘ τ)

theorem Good.app {f : Family J (a ⇒ b)} {x : Family J a} (p : Good (a ⇒ b) f) (q : Good a x) :
    Good b (fun s e t => f s e t (x s e t)) := p id id x q

theorem bottom (a : Ty) : Good a (J := J) (fun _ _ _ => black a) := by
  induction a with
  | atom => exact ⟨.empty,none,.empty,fun _ _ _ => rfl⟩
  | arr _ _ _ h => exact fun _ _ _ _ => h

theorem fundamental (v : Tm Γ a) (u : Bits J → Ops → Tape → Assignment Powers.Counts Γ)
    (h : ∀ {b} (i : Var Γ b), Good b (fun s e t => u s e t i)) :
    Good a (fun s e t => eval dark (u s e t) v) := by
  induction v with
  | var i => exact h i
  | con => exact bottom _
  | app _ _ k l => exact (k u h).app (l u h)
  | lam _ ih =>
    intro ρ τ x k
    apply ih (fun s e t => extend (x s e t) (u s (e ∘ ρ) (t ∘ τ)))
    intro _ i
    cases i with
    | vz => exact k
    | vs j => exact (h j).rename _ _

theorem closed (v : Tm [] a) : Good a (J := J) (fun _ _ _ => eval dark Powers.nil v) :=
  fundamental v (fun _ _ _ => Powers.nil) (fun j => nomatch j)

theorem endpoint (i : Nat) : Good o (J := J) (fun _ _ t => t i) :=
  ⟨.empty,some i,.empty,fun _ _ _ => rfl⟩

theorem shift {w : Word J} (h : Fine w) :
    Good U (fun s e _ => emit s e w) := by
  intro ρ _ x k
  obtain ⟨b,i,p,q⟩ := k
  refine ⟨_,i,.seq (h.replace (fun j => .letter (ρ j)) (fun _ => .letter _)) p,?_⟩
  intro s e t
  apply (congrArg (emit s (e ∘ ρ) w) (q s e t)).trans
  rw [emit,rename_word]

theorem letter (i : Nat) : Good U (J := J) (fun _ e _ => e i) := shift (.letter i)

end Matching.Adversary.Trace
