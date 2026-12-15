import QFBinder
import QFEquiv

/-! # Rendering successful scripts with exactly the available ports

Only one fresh tag is bound below a get. The tag environment can
use the first variable as a dummy for the absent second tag. Agreement
is only required at names carrying an actual index.
-/

namespace Matching.Adversary.Five

variable {m : Nat} {M : Queue.Machine m} {Γ : Ctx} {T : Type}

abbrev Token (M : Queue.Machine m) := Port (Move m) (End M)
abbrev Alphabet (M : Queue.Machine m) := List (Token M)

def Allows (M : Queue.Machine m) : Token M → Prop
  | .put a => a.get = false
  | .get a => a.get = true
  | .stop _ => True

def Complete (M : Queue.Machine m) (l : Alphabet M) := ∀ p, Allows M p → p ∈ l

def nameOne (w : T → Var Γ Bi) : Bool ⊕ T → Var (OneMore Γ) Bi
  | .inl _ => .vz
  | .inr t => acrossOne (w t)

def nameTwo (w : T → Var Γ Bi) : Bool ⊕ T → Var (TwoMore Γ) Bi
  | .inl false => .vs .vz
  | .inl true => .vz
  | .inr t => acrossTwo (w t)

def NamesAt (w : T → Var Γ Bi) (e : Assignment Nats Γ) (ρ : T → Option Nat)
    (b : T → B Nat) := ∀ t j, ρ t = some j → e (w t) = b t

theorem namesOne {w : T → Var Γ Bi} {e : Assignment Nats Γ} {ρ : T → Option Nat}
    {b : T → B Nat} (h : NamesAt w e ρ b) (p : Frame Nat) (c : Tags Nat) (n : Nat) :
    NamesAt (nameOne w) (bindVal (a := Bi) (c false) (added e p)) (grow ρ n true)
      (Sum.elim c b) := by
  intro t j h'
  rcases t with ((_ | _)|t)
  · rfl
  · cases h'
  · exact h t j h'

theorem namesTwo {w : T → Var Γ Bi} {e : Assignment Nats Γ} {ρ : T → Option Nat}
    {b : T → B Nat} (h : NamesAt w e ρ b) (p : Frame Nat) (c : Tags Nat) (n : Nat) :
    NamesAt (nameTwo w)
      (bindVal (a := Bi) (c true) (bindVal (a := Bi) (c false) (added e p)))
      (grow ρ n false) (Sum.elim c b) := by
  intro t j h'
  rcases t with ((_ | _)|t)
  · rfl
  · rfl
  · exact h t j h'

variable {l : Alphabet M} {o : Ops (Move m) (End M) Nat} {e : Assignment Nats Γ}

theorem read_put {s : Shelf l Γ} (h : Holds s e o) (a : Move m) (ok : Port.put a ∈ l)
    (f : Slot → Var Γ Un) (t : Var Γ Bi) (k : Piece Γ TwoChild) :
    valP e (ap (ap (give (a := Bi ⇒ TwoChild ⇒ Gnd) (label s (.put a) ok)
      (varsAt f)) (vr t)) k) = o.move a (bundleAt e f) (fun _ => e t)
        (fun p c => invoke (valP e k) p (c false) (c true)) := by
  erw [val_ap,val_ap,val_give,val_label h,assignment,putValue,invoke_pack]
  rfl

theorem read_get {s : Shelf l Γ} (h : Holds s e o) (a : Move m) (ok : Port.get a ∈ l)
    (f : Slot → Var Γ Un) (x y : Var Γ Bi) (k : Piece Γ OneChild) :
    valP e (ap (ap (ap (give (a := Bi ⇒ Bi ⇒ OneChild ⇒ Gnd) (label s (.get a) ok)
      (varsAt f)) (vr x)) (vr y)) k) = o.move a (bundleAt e f)
        (fun j => proj j (e x) (e y)) (fun p c => invoke (valP e k) p (c false)) := by
  erw [val_ap,val_ap,val_ap,val_give,val_label h,assignment,getValue,invoke_pack]
  rfl

theorem read_stop {s : Shelf l Γ} (h : Holds s e o) (a : End M) (ok : Port.stop a ∈ l)
    (f : Slot → Var Γ Un) (x : Var Γ Bi) :
    valP e (ap (give (a := Bi ⇒ Gnd) (label s (.stop a) ok) (varsAt f)) (vr x)) =
      o.stop a (bundleAt e f) (e x) := by
  erw [val_ap,val_give,val_label h,assignment,stopValue,invoke_pack]
  rfl

def putTerm (s : Shelf l Γ) (a : Move m) (ok : Port.put a ∈ l) (f : Slot → Var Γ Un)
    (t : Var Γ Bi) (k : Piece (TwoMore Γ) Gnd) : Piece Γ Gnd :=
  ap (ap (give (a := Bi ⇒ TwoChild ⇒ Gnd) (label s (.put a) ok)
    (varsAt f)) (vr t)) (twoLam k)

def getTerm (s : Shelf l Γ) (a : Move m) (ok : Port.get a ∈ l) (f : Slot → Var Γ Un)
    (x y : Var Γ Bi) (k : Piece (OneMore Γ) Gnd) : Piece Γ Gnd :=
  ap (ap (ap (give (a := Bi ⇒ Bi ⇒ OneChild ⇒ Gnd) (label s (.get a) ok)
    (varsAt f)) (vr x)) (vr y)) (oneLam k)

def stopTerm (s : Shelf l Γ) (a : End M) (ok : Port.stop a ∈ l) (f : Slot → Var Γ Un)
    (x : Var Γ Bi) : Piece Γ Gnd :=
  ap (give (a := Bi ⇒ Gnd) (label s (.stop a) ok) (varsAt f)) (vr x)

def renderTerm (full : Complete M l) :
    {T : Type} → {Γ : Ctx} → Program M T → Shelf l Γ →
    (Slot → Var Γ Un) → (T → Var Γ Bi) → Piece Γ Gnd
  | _, _, .stop a t, ops, f, names => stopTerm ops a (full _ trivial) f (names t)
  | _, Γ, .move a x y k, ops, f, names =>
    if g : a.get = true then
      getTerm ops a (full _ g) f (names x) (names y)
        (renderTerm full k (shelfShift ops acrossOne) (bundleOne Γ) (nameOne names))
    else
      putTerm ops a (full _ (Bool.eq_false_iff.mpr g)) f (names x)
        (renderTerm full k (shelfShift ops acrossTwo) (bundleTwo Γ) (nameTwo names))

theorem render {ρ : T → Option Nat} {n : Nat} {w : Program M T} {plan : Trace M}
    (h : Fits ρ n w plan) (full : Complete M l)
    (ops : Shelf l Γ) (f : Slot → Var Γ Un) (names : T → Var Γ Bi) :
    ∀ (o : Ops (Move m) (End M) Nat) (e : Assignment Nats Γ)
      (b : T → B Nat), Holds ops e o → NamesAt names e ρ b →
      valP e (renderTerm full w ops f names) = exec o (bundleAt e f) b w := by
  induction h generalizing Γ with
  | @stop Y a ρ n i t used =>
    intro o e b table tags
    erw [renderTerm,stopTerm,read_stop table]
    exact congrArg (o.stop a (bundleAt e f)) (tags _ _ used)
  | @move Y a ρ n i x y k r plan st data tail ih =>
    cases g : a.get with
    | false =>
      rw [g] at ih data
      obtain ⟨_,rfl⟩ := (show r = [] ∧ x = y from data)
      have ok := ih (shelfShift ops acrossTwo) (bundleTwo Γ) (nameTwo names)
      intro o e b table tags
      erw [renderTerm,dite_eq_right (Bool.eq_false_iff.mp g),putTerm,read_put table,exec]
      refine congr (congrArg (o.move a (bundleAt e f)) ?_) ?_
      · funext j
        cases j <;> exact tags _ _ st
      · funext p c
        have eq := ok o _ _ (shelf_two table p (c false) (c true)) (namesTwo tags p c n)
        rw [added_two] at eq
        exact eq
    | true =>
      rw [g] at ih data
      obtain ⟨j,_,read⟩ := (show ∃ j, r = [j] ∧ ρ y = some j from data)
      have ok := ih (shelfShift ops acrossOne) (bundleOne Γ) (nameOne names)
      intro o e b table tags
      erw [renderTerm,dite_eq_left g,getTerm,read_get table,exec]
      refine congr (congrArg (o.move a (bundleAt e f)) ?_) ?_
      · funext index
        cases index
        · exact tags _ _ st
        · exact tags _ _ read
      · funext p c
        have eq := ok o _ _ (shelf_one table p (c false)) (namesOne tags p c n)
        rw [added_one] at eq
        exact eq

def renderRoot (w : Program M Unit) (full : Complete M l) (ops : Shelf l Γ) :
    Piece Γ OneChild :=
  oneLam (renderTerm full w (shelfShift ops acrossOne) (bundleOne Γ) (fun _ => .vz))

theorem render_root {w : Program M Unit} {plan : Trace M} (h : Fits initial 1 w plan)
    (full : Complete M l) (ops : Shelf l Γ) :
    ∀ (o : Ops (Move m) (End M) Nat) (e : Assignment Nats Γ),
      Holds ops e o → ∀ (p : Frame Nat) (b : B Nat),
      invoke (valP e (renderRoot w full ops)) p b = exec o p (fun _ => b) w := by
  have ok := render h full (shelfShift ops acrossOne) (bundleOne Γ) (fun _ => .vz)
  intro o e table p b
  have eq := ok o _ (fun _ => b) (shelf_one table p b) (fun _ _ _ => rfl)
  rw [added_one] at eq
  exact eq

def addPort (a : Token M) (s : Shelf l Γ) : Shelf (a :: l) (portTy a :: Γ) :=
  fun p h => if e : p = a then e.symm ▸ (Var.vz : Var (portTy a :: Γ) (portTy a))
    else .vs (s p ((List.mem_cons.mp h).resolve_left e))

theorem addPort_ok {s : Shelf l Γ} (h : Holds s e o) (a : Token M) :
    Holds (addPort a s) (bindVal (assignment o a) e) o := by
  intro p m
  by_cases eq : p = a
  · subst p
    simp [addPort,bindVal,extend]
  · rw [addPort,dite_eq_right eq]
    exact h _ _

def Plenty (l rest : Alphabet M) := ∀ p, Allows M p → p ∈ l ∨ p ∈ rest

theorem enough {rest : Alphabet M} {a : Token M} (full : Plenty l (a :: rest)) :
    Plenty (a :: l) rest := by
  intro p ok
  rcases full p ok with x|x
  · exact .inl (.tail _ x)
  · rcases List.mem_cons.mp x with e|y
    · exact .inl (List.mem_cons.mpr (.inl e))
    · exact .inr y

abbrev MakeRoot (M : Queue.Machine m) :=
  ∀ {l : Alphabet M} {Γ : Ctx}, Complete M l → Shelf l Γ → Piece Γ OneChild

def closeTerm (make : MakeRoot M) :
    (rest : Alphabet M) → {l : Alphabet M} → {Γ : Ctx} → Shelf l Γ → Plenty l rest →
      Piece Γ (unknown rest)
  | [], _, _, ops, full => make (fun p a => (full p a).resolve_right List.not_mem_nil) ops
  | a :: rest, _, _, ops, full =>
    absP (closeTerm make rest (addPort a ops) (enough full)) (port_small a)

def fromScript (w : Program M Unit) : MakeRoot M :=
  fun {_ _} full ops => renderRoot w full ops

theorem render_tail {w : Program M Unit} {plan : Trace M} (h : Fits initial 1 w plan)
    (rest : Alphabet M) (ops : Shelf l Γ) (full : Plenty l rest) :
    ∀ (o : Ops (Move m) (End M) Nat) (e : Assignment Nats Γ),
      Holds ops e o → ∀ (p : Frame Nat) (b : B Nat),
      answer o rest (valP e (closeTerm (fromScript w) rest ops full)) p b =
        exec o p (fun _ => b) w := by
  induction rest generalizing Γ l with
  | nil =>
    rw [closeTerm]
    exact render_root h _ ops
  | cons a rest ih =>
    rw [closeTerm]
    exact fun o _ t => ih (addPort a ops) (enough full) o _ (addPort_ok t a)

def emptyShelf (M : Queue.Machine m) : Shelf ([] : Alphabet M) [] := fun _ h => nomatch h

def realizeRoot (make : MakeRoot M) (full : Complete M l) : Piece [] (unknown l) :=
  closeTerm make l (emptyShelf M) (fun p a => .inr (full p a))

def realizeScript (w : Program M Unit) (full : Complete M l) : Piece [] (unknown l) :=
  realizeRoot (fromScript w) full

theorem render_closed {w : Program M Unit} {plan : Trace M}
    (h : Fits initial 1 w plan) (full : Complete M l) :
    ∀ (o : Ops (Move m) (End M) Nat) (p : Frame Nat) (b : B Nat),
      answer o l (valP blank (realizeScript w full)) p b =
        run o (fun _ => p) (fun _ => b) void (script () w) := by
  intro o p b
  rw [script_exec]
  exact render_tail h l (emptyShelf M) (fun p a => .inr (full p a))
    o blank (fun _ h => nomatch h) p b

end Matching.Adversary.Five
