import RelayCount

/-! Disjoint branches of the plan have disjoint path labels. Only
a child that fails on blank can contribute a transmitting head.
A successful reset must therefore come from a different branch. -/
namespace Matching.Relay

open Star (U)
open Profile (Callback)

variable {i k : Nat} {w : Image (Callback i k)} {l : Path} {p : Paint}

def Sent (g : Nat → Point (U i)) (l : Path) (z : Cell) (j : Ink) :=
  ∃ a, (unary (g a) hole).1 = none ∧ Inside (child l a) z j

def Output (g : Nat → Point (U i)) (x : Cell) := ∃ a, x = unary (g a) hole

theorem fresh {j : Ink} {a : Nat} {z : Cell} {v : Print}
    (h : Inside (child l a) z j) (e : z.1 = some v) :
    j ≠ mark l v.first ∧ clear j = v.first := by
  obtain ⟨r,rfl⟩ := h _ e
  refine ⟨?_,rfl⟩
  intro p
  have q := congrArg List.length (List.cons.inj p).1
  simp [child] at q

theorem different {x y : Ink} {a b : Nat} {z : Cell} {v : Print}
    (h : Inside (child l a) z x) (k : Inside (child l b) z y)
    (e : z.1 = some v) (n : a ≠ b) : x ≠ y ∧ clear x = clear y := by
  obtain ⟨r,rfl⟩ := h _ e
  obtain ⟨t,rfl⟩ := k _ e
  refine ⟨?_,rfl⟩
  intro p
  have q := (List.cons.inj p).1
  simp [child,n] at q

theorem separate (h : Real (Callback i k) w) (p : Paint) (b : Nat → Plan)
    (l : Path) (d : Nat)
    (ih : ∀ j, Improves (once i k (w p)) (visit (copies w p) (b j) (child l j) (d+1) clearEnv)) :
    let g := kids (copies w p) b l d clearEnv
    Separate (Sent g l (once i k (w p))) (Output g)
      (once i k (w (mark l ∘ p))) (once i k (w p)) := by
  let g := kids (copies w p) b l d clearEnv
  let s := once i k (w (mark l ∘ p))
  let z := once i k (w p)
  have fromHead {c} (f : s.1 = some c) :
      z.1 = some c.wash ∧ c.first = mark l c.wash.first := by
    have m : z.1 = some c.wash := by
      have e : wash s = z := once_wash h p l
      rw [← e]
      change s.1.map _ = _
      rw [f]; rfl
    exact ⟨m,once_stamp h p l _ _ f m⟩
  refine ⟨once_wash h p l,?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    rw [at_kid,put_hole]
    exact ih j
  · rintro c j f ⟨a,_,t⟩
    obtain ⟨m,r⟩ := fromHead f
    rw [r]
    exact fresh t m
  · rintro c j _ v f u ⟨a,rfl⟩ e
    obtain ⟨m,r⟩ := fromHead f
    have g' : Inside (child l a) z v.first := by
      rcases local_head h p b l d a hole v e with eq | yes
      · rw [eq] at e; cases e
      · exact yes
    rcases u with rfl | ⟨t,o,b'⟩
    · rw [r]; exact fresh g' m
    · apply different g' b' m
      intro q
      cases q
      rw [o] at e; cases e

end Matching.Relay
