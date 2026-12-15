import AdvCounter

/-! # Words of unary operations and the fresh endpoint argument -/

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

def insert (f : Base → Base) (e : Ops) : Ops
  | 0 => f
  | j+1 => e j

def use (w : Word J) (s : Bits J) (e : Ops) (f : Base → Base) := emit s (insert f e) w

/-! Kripke semantics with independent unary letters and endpoints.
The endpoint may be black. Letters act by arbitrary unary functions,
so a fresh one can be instantiated by a constant function too. -/
open Trim
open Powers (Model dark black)

abbrev Tape := Nat → Base
abbrev Reindex := Nat → Nat
abbrev Family (J : Type) (a : Ty) := Bits J → Ops → Tape → Model a

variable {Γ : Ctx} {a b : Ty}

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

/-! Open a term on a fresh endpoint and, at type C, a fresh
letter. At both types the endpoint is either passed or discarded,
uniformly across all assignments of the switches. -/

def Silent (f : Family J U) := ∀ s e t x y, f s e t x = f s e t y

def Moves (f : Family J U) := ∃ w, Fine w ∧ ∀ s e t, f s e t = emit s e w

def front (x : Base) (t : Tape) : Tape
  | 0 => x
  | j+1 => t j

theorem unary {f : Family J U} (p : Good U f) : Silent f ∨ Moves f := by
  have h : Ground (fun s e t => f s e (t ∘ Nat.succ) (t 0)) := p id Nat.succ _ (endpoint 0)
  obtain ⟨w,i,k,a⟩ := h
  rcases i with _|(_|j)
  · exact Or.inl (fun s e t x y =>
      (a s e (front x t)).trans (a s e (front y t)).symm)
  · exact Or.inr ⟨w,k,fun s e t => funext (fun x => a s e (front x t))⟩
  · exact Or.inl (fun s e t x y =>
      (a s e (front x t)).trans (a s e (front y t)).symm)

def Erases (p : Family J C) := ∀ s e t x y, p s e t id x = p s e t id y

def Uses (p : Family J C) := ∃ w, Fine w ∧ ∀ s e t g, p s e t g = use w s e g

theorem church {p : Family J C} (k : Good C p) : Erases p ∨ Uses p := by
  have h : Ground (fun s e t => p s (e ∘ Nat.succ) (t ∘ Nat.succ) (e 0) (t 0)) :=
    k Nat.succ Nat.succ _ (letter 0) id id _ (endpoint 0)
  obtain ⟨w,i,r,a⟩ := h
  rcases i with _|(_|j)
  · exact Or.inl (fun s e t x y =>
      (a s (insert id e) (front x t)).trans (a s (insert id e) (front y t)).symm)
  · exact Or.inr ⟨w,r,fun s e t g => funext (fun x => a s (insert g e) (front x t))⟩
  · exact Or.inl (fun s e t x y =>
      (a s (insert id e) (front x t)).trans (a s (insert id e) (front y t)).symm)

end Matching.Adversary.Trace
