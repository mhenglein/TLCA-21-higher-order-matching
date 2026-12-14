import AdvSwitchProjection

/-! Two independent banks of switches. Three corner observations
can force one coordinate of the first bank, even as the second
bank varies freely. -/
namespace Matching.Adversary.Switch

variable {J : Type}

def Curve (v : Run J → Option Nat) :=
  (∀ s, v s = none) ∨ ∃ w, Cost w ∧ ∀ s, v s = some (w s)

theorem Curve.has {v : Run J → Option Nat} (h : Curve v) {r : Run J} {n : Nat}
    (e : v r = some n) : ∃ w, Cost w ∧ w r = n ∧ ∀ s, v s = some (w s) := by
  rcases h with k|⟨w,c,k⟩
  · rw [k] at e; cases e
  · exact ⟨w,c,Option.some.inj ((k _).symm.trans e),k⟩

theorem Curve.rises {v : Run J → Option Nat} (h : Curve v) {m n : Nat}
    (e : v lo = some m) (f : v hi = some n) : m ≤ n := by
  obtain ⟨w,c,r,k⟩ := h.has e
  have q := Option.some.inj ((k _).symm.trans f)
  exact r ▸ q ▸ c.lower _

theorem Curve.flat {v : Run J → Option Nat} (h : Curve v) {m : Nat}
    (e : v lo = some m) (f : v hi = some m) (s : J → Bool) : v (some s) = some m := by
  obtain ⟨w,c,r,k⟩ := h.has e
  have q := Option.some.inj ((k _).symm.trans f)
  have a := c.lower s
  have b := c.upper s
  rw [k,show w (some s) = m by omega]

theorem Curve.project {v : Run J → Option Nat} (h : Curve v) {m n : Nat}
    (e : v lo = some 1) (f : v hi = some m) (g : v boost = some n)
    (p : 2 ≤ m) (q : n ≤ 4) : ∃ j, ∀ s, v (some s) = some (level (s j)) := by
  obtain ⟨w,c,r,k⟩ := h.has e
  have a := Option.some.inj ((k _).symm.trans f)
  have b := Option.some.inj ((k _).symm.trans g)
  obtain ⟨_,j,u⟩ := c.small r (by omega) (by omega)
  exact ⟨j,fun s => by rw [k,u]⟩

theorem grid (v : Run J → Run J → Option Nat)
    (rows : ∀ x, Curve (v x)) (cols : ∀ y, Curve (fun s => v s y))
    (p : v lo hi = some 1) (q : v hi lo = some 2) (r : v boost hi = some 4) :
    ∃ j, ∀ s t, v (some s) (some t) = some (level (s j)) := by
  obtain ⟨a,c,x,e⟩ := (rows lo).has p
  obtain ⟨b,d,y,f⟩ := (rows hi).has q
  obtain ⟨g,k,z,h⟩ := (rows boost).has r
  have low : v lo lo = some 1 := by
    have le : a lo ≤ a hi := c.lower _
    have nz : a lo ≠ 0 := fun m => by have := c.zero m hi; omega
    rw [e,show a lo = 1 by omega]
  have left : g lo ≤ 4 := by have l : g lo ≤ g hi := k.lower _; omega
  have right : 2 ≤ b hi := by have l : b lo ≤ b hi := d.lower _; omega
  obtain ⟨i,l⟩ := (cols lo).project low q (h lo) (Nat.le_refl _) left
  obtain ⟨j,u⟩ := (cols hi).project p (f hi) r right (Nat.le_refl _)
  have eq : i = j := by
    classical
    apply Classical.byContradiction
    intro ne
    let s : J → Bool := fun a => decide (i = a)
    have a := (rows (some s)).rises (l s) (u s)
    simp [s,level,ne] at a
  subst j
  exact ⟨i,fun s t => (rows (some s)).flat (l s) (u s) t⟩

end Matching.Adversary.Switch
