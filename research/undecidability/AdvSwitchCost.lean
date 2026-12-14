import AdvWorld

/-! The extra run doubles the selected action at all positions.
A change from one to two must cost at least four on that run. -/
namespace Matching.Adversary.Switch

abbrev Run (J : Type) := Option (J → Bool)

variable {J : Type}

def lo : Run J := some (fun _ => false)
def hi : Run J := some (fun _ => true)
def boost : Run J := none

def level (s : Bool) : Nat := if s then 2 else 1

structure Cost (w : Run J → Nat) : Prop where
  lower : ∀ s, w lo ≤ w (some s)
  upper : ∀ s, w (some s) ≤ w hi
  grows : w hi ≤ w boost
  zero : w lo = 0 → ∀ s, w s = 0
  small : w lo = 1 → 2 ≤ w hi → w boost ≤ 4 →
    w boost = 4 ∧ ∃ j, ∀ s, w (some s) = level (s j)

variable {v w : Run J → Nat}

theorem fixed (m : Nat) : Cost (J := J) (fun _ => m) :=
  ⟨fun _ => Nat.le_refl _,fun _ => Nat.le_refl _,Nat.le_refl _,fun e _ => e,
    fun h k => by omega⟩

theorem Cost.between (c : Cost v) (s : Run J) : v lo ≤ v s ∧ v s ≤ v boost := by
  cases s with
  | none => exact ⟨Nat.le_trans (c.lower _) c.grows,Nat.le_refl _⟩
  | some a => exact ⟨c.lower a,Nat.le_trans (c.upper a) c.grows⟩

theorem Cost.add (c : Cost v) (d : Cost w) : Cost (fun s => v s + w s) := by
  refine ⟨fun s => Nat.add_le_add (c.lower s) (d.lower s),
    fun s => Nat.add_le_add (c.upper s) (d.upper s),Nat.add_le_add c.grows d.grows,?_,?_⟩
  · intro h s
    rw [c.zero (by omega),d.zero (by omega)]
  · intro a b e
    by_cases k : v lo = 0
    · have q : v = (fun _ => 0) := funext (c.zero k)
      subst v
      simp only [Nat.zero_add] at a b e ⊢
      exact d.small a b e
    · have q : w = (fun _ => 0) := funext (d.zero (by omega))
      subst w
      simp only [Nat.add_zero] at a b e ⊢
      exact c.small a b e

def choose (j : J) (l h : Run J → Nat) : Run J → Nat
  | none => h boost + h boost
  | some s => if s j then h (some s) else l (some s)

theorem Cost.toggle (j : J) (c : Cost v) (d : Cost w) (m : ∀ s, v s ≤ w s)
    (z : ∀ s, v s = 0 → w s = 0) : Cost (choose j v w) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro s
    change v lo ≤ (if s j then w (some s) else v (some s))
    split
    · exact Nat.le_trans (c.lower s) (m _)
    · exact c.lower s
  · intro s
    change (if s j then w (some s) else v (some s)) ≤ w hi
    split
    · exact d.upper s
    · exact Nat.le_trans (m _) (d.upper s)
  · change w hi ≤ w boost + w boost
    exact Nat.le_trans d.grows (Nat.le_add_right _ _)
  · intro h s
    have a := c.zero h
    have b := d.zero (z _ h)
    cases s <;> simp [choose,a,b]
  · intro p q k
    change v lo = 1 at p
    change 2 ≤ w hi at q
    change w boost + w boost ≤ 4 at k
    have g := d.grows
    have b : w boost = 2 := by omega
    have e := m boost
    have a : v hi = 1 := by
      have x : v lo ≤ v hi := c.lower _
      have y := c.grows
      by_cases r : v hi = 2
      · have := (c.small p (by omega) (by omega)).1
        omega
      · omega
    have r : w lo = 2 := by
      have x := m lo
      have y := (d.between lo).2
      by_cases r : w lo = 1
      · have := (d.small r q (by omega)).1
        omega
      · omega
    refine ⟨show w boost + w boost = 4 by omega,j,fun s => ?_⟩
    have x := c.lower s
    have y := c.upper s
    have u := d.lower s
    have t := d.upper s
    simp only [choose,level]
    split <;> omega

end Matching.Adversary.Switch
