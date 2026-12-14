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

/-! Split at the first occurrence of a letter, uniformly in all
switch settings. Its prefix remains admissible. -/
namespace Matching.Adversary.Trace

variable {J : Type}

structure Split (w : Word J) (i : Nat) (a b : Word J) : Prop where
  fine : Fine a
  fresh : ¬ has a i
  tail : inside b w
  atRun : ∀ s e x, emit s e w x = emit s e a (e i (emit s e b x))

theorem Split.append {w a b : Word J} {i : Nat} (h : Split w i a b) (r : Word J) :
    Split (.seq w r) i a (.seq b r) := by
  refine ⟨h.fine,h.fresh,?_,?_⟩
  · intro j k
    rcases k with p|q
    · exact Or.inl (h.tail _ p)
    · exact Or.inr q
  · intro s e x
    rw [emit,emit,h.atRun]

theorem Split.prepend {w a b : Word J} {i : Nat} (h : Split w i a b)
    {r : Word J} (f : Fine r) (p : ¬ has r i) : Split (.seq r w) i (.seq r a) b := by
  refine ⟨.seq f h.fine,fun k => Or.elim k p h.fresh,fun j k => Or.inr (h.tail j k),?_⟩
  intro s e x
  rw [emit,emit,h.atRun]

theorem first {w : Word J} (f : Fine w) (i : Nat) (h : has w i) :
    ∃ a b, Split w i a b := by
  induction f with
  | empty => cases h
  | letter j =>
    obtain rfl : i = j := h
    exact ⟨.empty,.empty,.empty,fun p => p,fun _ p => p.elim,fun _ _ _ => rfl⟩
  | @seq a b fa _ l r =>
    by_cases p : has a i
    · obtain ⟨_,_,k⟩ := l p
      exact ⟨_,_,k.append b⟩
    · obtain ⟨_,_,k⟩ := r (Or.resolve_left h p)
      exact ⟨_,_,k.prepend fa p⟩
  | @more a b j _ d l =>
    obtain ⟨_,_,k⟩ := l (Or.elim h id (d i))
    exact ⟨_,_,k.append (.gate j b)⟩

def insert (f : Base → Base) (e : Ops) : Ops
  | 0 => f
  | j+1 => e j

def fill (w : Word J) : Nat → Word J
  | 0 => w
  | j+1 => .letter j

theorem fill_fine {w : Word J} (p : Fine w) : ∀ i, Fine (fill w i)
  | 0 => p
  | _+1 => .letter _

theorem emit_fill (s : Bits J) (e : Ops) (w u : Word J) (x : Base) :
    emit s e (replaceLetters (fill u) w) x = emit s (insert (emit s e u) e) w x := by
  rw [emit_replace]
  exact same_emit _ _ _ _ _ (fun i _ => by cases i <;> rfl)

theorem emit_id (s : Bits J) (e : Ops) (w : Word J) (x : Base) :
    emit s e (replaceLetters (fill .empty) w) x = emit s (insert id e) w x :=
  emit_fill _ _ _ _ _

theorem ignore {w : Word J} (h : ¬ has w 0) (s : Bits J) (e : Ops)
    (f g : Base → Base) (x : Base) :
    emit s (insert f e) w x = emit s (insert g e) w x := by
  apply same_emit
  intro i p
  cases i with
  | zero => exact (h p).elim
  | succ => rfl

theorem reuse {w v : Word J} (p : inside v w) (u : Word J) :
    inside (replaceLetters (fill u) v) (.seq u (replaceLetters (fill .empty) w)) := by
  intro i t
  obtain ⟨j,k,m⟩ := (has_replace _ _ _).mp t
  cases j with
  | zero => exact Or.inl m
  | succ j => exact Or.inr ((has_replace _ _ _).mpr ⟨j+1,p _ k,m⟩)

end Matching.Adversary.Trace

/-! Recomputing p at the current endpoint can only add a suffix
of old letters. This is the reason for using p id in both switches. -/
namespace Matching.Adversary.Trace

variable {J : Type}

def use (w : Word J) (s : Bits J) (e : Ops) (f : Base → Base) := emit s (insert f e) w

theorem splice {w u : Word J} (p : Fine w) (q : Fine u) (j : J) :
    ∃ t : Word J, Fine t ∧ ∀ s e x,
      let a := use w s e
      let h := fun y => emit s e u (a id y)
      (if s j then a h x else a (fun _ => h x) x) = emit s e t x := by
  by_cases m : has w 0
  · obtain ⟨l,r,k⟩ := first p 0 m
    let z := replaceLetters (fill .empty) w
    let y := Word.seq u z
    have b : Fine y := .seq q (p.replace _ (fill_fine .empty))
    let v := replaceLetters (fill .empty) l
    let a := Word.seq v y
    let tail := replaceLetters (fill y) r
    have g : Fine a := .seq (k.fine.replace _ (fill_fine .empty)) b
    have f : inside tail a := fun i h => Or.inr (reuse k.tail y i h |>.elim id Or.inr)
    refine ⟨_,.more j g f,?_⟩
    intro s e x
    have er (x) : emit s e z x = use w s e id x := emit_id _ _ _ _
    have ey : emit s e y = fun x => emit s e u (use w s e id x) := by
      funext t
      rw [show y = Word.seq u z from rfl,emit,er]
    have vq (d : Base → Base) (t : Base) :
        emit s (insert d e) l t = emit s e v t :=
      (ignore k.fresh _ _ _ id _).trans (emit_id _ _ _ _).symm
    dsimp only
    rw [← ey]
    cases h : s j with
    | false =>
      simp only [Bool.false_eq_true,if_false,emit,h]
      rw [← congrFun ey x]
      change emit s (insert (fun _ => emit s e y x) e) w x = emit s e a x
      rw [k.atRun,vq]
      rfl
    | true =>
      simp only [if_true,emit,h]
      change emit s (insert (emit s e y) e) w x = emit s e a (emit s e tail x)
      rw [k.atRun,vq]
      unfold tail a
      rw [emit_fill s e r y x]
      rfl
  · refine ⟨_,p.replace _ (fill_fine .empty),?_⟩
    intro s e x
    rw [emit_id]
    dsimp only [use]
    split <;> exact ignore m _ _ _ _ _

end Matching.Adversary.Trace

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

/-! Open a term on a fresh endpoint and, at type C, a fresh
letter. At both types the endpoint is either passed or discarded,
uniformly across all assignments of the switches. -/
namespace Matching.Adversary.Trace

open Trim
variable {J : Type}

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
