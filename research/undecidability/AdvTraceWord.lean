import AdvSwitchAction

/-! A finite word whose letters can be gated by switches. A gate
may only add letters that were already present in a mandatory prefix.
Order matters, in particular at the first occurrence of a letter. -/
namespace Matching.Adversary.Trace

abbrev Bits (J : Type) := J → Bool
abbrev Base := Option Nat
abbrev Ops := Nat → Base → Base

inductive Word (J : Type) where
  | empty
  | letter (i : Nat)
  | seq (a b : Word J)
  | gate (j : J) (b : Word J)

variable {J : Type}

def has : Word J → Nat → Prop
  | .empty, _ => False
  | .letter i, t => t = i
  | .seq a b, t => has a t ∨ has b t
  | .gate _ b, t => has b t

def inside (u v : Word J) := ∀ i, has u i → has v i

inductive Fine : Word J → Prop where
  | empty : Fine .empty
  | letter (i : Nat) : Fine (.letter i)
  | seq {a b : Word J} : Fine a → Fine b → Fine (.seq a b)
  | more {a b : Word J} (j : J) : Fine a → inside b a → Fine (.seq a (.gate j b))

def emit (s : Bits J) (e : Ops) : Word J → Base → Base
  | .empty, x => x
  | .letter i, x => e i x
  | .seq a b, x => emit s e a (emit s e b x)
  | .gate j b, x => if s j then emit s e b x else x

def replaceLetters (f : Nat → Word J) : Word J → Word J
  | .empty => .empty
  | .letter i => f i
  | .seq a b => .seq (replaceLetters f a) (replaceLetters f b)
  | .gate j b => .gate j (replaceLetters f b)

theorem has_replace (f : Nat → Word J) (w : Word J) (i : Nat) :
    has (replaceLetters f w) i ↔ ∃ j, has w j ∧ has (f j) i := by
  induction w with
  | empty => simp [replaceLetters,has]
  | letter j => simp [replaceLetters,has]
  | seq a b ha hb =>
    rw [replaceLetters,has,ha,hb]
    constructor
    · rintro (⟨j,p,q⟩|⟨j,p,q⟩)
      · exact ⟨j,Or.inl p,q⟩
      · exact ⟨j,Or.inr p,q⟩
    · rintro ⟨j,p,q⟩
      rcases p with p|p
      · exact Or.inl ⟨_,p,q⟩
      · exact Or.inr ⟨_,p,q⟩
  | gate j w h => exact h

theorem inside.replace {a b : Word J} (h : inside a b) (f : Nat → Word J) :
    inside (replaceLetters f a) (replaceLetters f b) := by
  intro i k
  obtain ⟨j,p,q⟩ := (has_replace _ _ _).mp k
  exact (has_replace _ _ _).mpr ⟨j,h j p,q⟩

theorem Fine.replace {w : Word J} (h : Fine w) (f : Nat → Word J) (d : ∀ i, Fine (f i)) :
    Fine (replaceLetters f w) := by
  induction h with
  | empty => exact .empty
  | letter i => exact d i
  | seq _ _ ha hb => exact .seq ha hb
  | more j _ q ha => exact .more j ha (q.replace _)

theorem emit_replace (s : Bits J) (e : Ops) (w : Word J) (f : Nat → Word J) (x : Base) :
    emit s e (replaceLetters f w) x = emit s (fun i => emit s e (f i)) w x := by
  induction w generalizing x with
  | empty | letter => rfl
  | seq _ _ a b => rw [replaceLetters,emit,emit,b,a]
  | gate _ _ h => rw [replaceLetters,emit,emit,h]

theorem same_emit (s : Bits J) (e d : Ops) (w : Word J) (x : Base)
    (h : ∀ i, has w i → e i = d i) : emit s e w x = emit s d w x := by
  induction w generalizing x with
  | empty => rfl
  | letter j => exact congrFun (h j rfl) x
  | seq a b p q =>
    rw [emit,emit,q _ (fun i k => h i (Or.inr k)),p _ (fun i k => h i (Or.inl k))]
  | gate i b p =>
    rw [emit,emit,p _ h]

end Matching.Adversary.Trace
