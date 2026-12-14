import AdvWireSource

/-! Restrict the colour test to a chosen triple. This fixes one
position. Binary recolourings extend it to the entire palette. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}

open Colours (Hue Pattern)

structure Triple (D : Type) where
  put : Hue → D
  get : D → Hue
  cancel : ∀ i, get (put i) = i

def subsetTriple (m : Nat) : Triple (Fin (m+3)) where
  put i := ⟨i.val,by omega⟩
  get d := if h : d.val < 3 then ⟨d.val,h⟩ else 0
  cancel i := by simp [i.isLt]

structure Rule (f : Env D n → D) : Prop where
  agrees : ∀ c, f (constant c) = c
  depends : ∀ u v c, f u = c → (∀ i, u i = c ↔ v i = c) → f v = c

variable (t : Triple D) {f : Env D n → D}

theorem Triple.inject {a b : Hue} : t.put a = t.put b ↔ a = b :=
  ⟨fun e => (t.cancel a).symm.trans ((congrArg t.get e).trans (t.cancel b)),congrArg _⟩

theorem Triple.other (c : D) : ∃ i, t.put i ≠ c := by
  by_cases h : t.put 0 = c
  · exact ⟨1,fun e => (show (1 : Hue) ≠ 0 by decide) ((t.inject).mp (e.trans h.symm))⟩
  · exact ⟨0,h⟩

include t in
theorem Rule.range (p : Rule f) (u) : ∃ i, u i = f u := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i,a⟩ := t.other (f u)
  have e := p.depends u (constant (t.put i)) (f u) rfl
    (fun j => iff_of_false (fun k => h ⟨j,k⟩) a)
  exact a ((p.agrees _).symm.trans e)

def serial (u : Env D n) : Fin (n+1) → D :=
  Fin.cases (u none) (fun i => u (some i))

def index : Name n → Fin (n+1)
  | none => 0
  | some i => i.succ

theorem serial_index (u : Env D n) (i : Name n) : serial u (index i) = u i := by
  cases i <;> rfl

def paint (x : Pattern (n+1)) : Env D n := fun i => t.put (x (index i))

def restrict (f : Env D n → D) (x : Pattern (n+1)) := t.get (f (paint t x))

theorem Rule.inside (p : Rule f) (x : Pattern (n+1)) :
    t.put (restrict t f x) = f (paint t x) := by
  obtain ⟨i,e⟩ := p.range t (paint t x)
  unfold restrict
  rw [← e,paint,t.cancel]

theorem Rule.triple (p : Rule f) : Colours.Law (restrict t f) where
  agrees c := by
    apply t.inject.mp
    rw [p.inside]
    exact p.agrees _
  depends u v c h k := by
    apply t.inject.mp
    rw [p.inside]
    apply p.depends (paint t u)
    · rw [← p.inside t u,h]
    · exact fun i => t.inject.trans ((k _).trans t.inject.symm)

theorem Rule.chosen (p : Rule f) : ∃ i, ∀ x : Env Hue n,
    f (moveNames t.put x) = t.put (x i) := by
  obtain ⟨j,h⟩ := Colours.position (p.triple t)
  have a (x : Env Hue n) : f (moveNames t.put x) = t.put (serial x j) := by
    have e : moveNames t.put x = paint t (serial x) := by
      funext i
      exact congrArg t.put (serial_index _ _).symm
    rw [e,← p.inside t (serial x),h]
  cases j using Fin.cases with
  | zero => exact ⟨none,a⟩
  | succ i => exact ⟨some i,a⟩

include t in
theorem Rule.position (p : Rule f) : ∃ i, ∀ u, f u = u i := by
  classical
  obtain ⟨i,h⟩ := p.chosen t
  refine ⟨i,fun u => ?_⟩
  obtain ⟨a,k⟩ := t.other (u i)
  let v : Env D n := fun j => if u j = u i then u i else t.put a
  have g : f v ≠ t.put a := by
    intro e
    obtain ⟨b,z⟩ := t.other (t.put a)
    let x : Env Hue n := fun j => if u j = u i then b else a
    have l := p.depends v (moveNames t.put x) (t.put a) e (by
      intro j
      by_cases q : u j = u i <;> simp [v,x,q,moveNames,k.symm,z])
    rw [h] at l
    simp only [x,if_pos rfl] at l
    exact z l
  have e : f v = u i := by
    obtain ⟨j,l⟩ := p.range t v
    unfold v at l
    split at l
    · exact l.symm
    · exact (g l.symm).elim
  apply p.depends v u _ e
  intro j
  by_cases q : u j = u i <;> simp [v,q,k]

end Matching.Adversary.Arena.Paths
