import ScanLimitType

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}

def flags : Tab Bool where
  enc := Data.bit
  inj := by intro x y; cases x <;> cases y <;> simp [Data.bit,Data.yes]
  rows := [true,false]
  full := by intro b; cases b <;> simp
  default := true

def yesAt (m x : Data) := decide (get m x = Data.yes)

theorem yes_fn (a : Tab A) (m : A → Bool) (x : A) :
    yesAt ((a.fn flags).enc m) (a.enc x) = m x := by
  rw [yesAt,get_fn]
  cases m x <;> rfl

def pull (w v r : Data) := build w fun j => get v (get r j)

theorem pull_tag (w : Tab A) (b : Tab B) (v : A → B) (r : A → A) :
    pull w.tag ((w.fn b).enc v) ((w.fn w).enc r) = (w.fn b).enc (fun j => v (r j)) := by
  apply build_fn
  intro j
  rw [get_fn,get_fn]

theorem eff_old {o : B → Data} {v : X → B} (h : Effective i o v) :
    Effective (pairCode i id) o (fun p => v p.1) := eff_comp (eff_fst i id) h

theorem eff_new (i : X → Data) : Effective (pairCode i id) id Prod.snd := eff_snd i id

theorem eff_yes {m y : X → Data} (h : Effective i id m) (j : Effective i id y) :
    Effective i Data.bit (fun x => yesAt (m x) (y x)) :=
  eff_eq (eff_get h j) (eff_const _ id .yes)

theorem eff_bit {v : X → Bool} (h : Effective i Data.bit v) :
    Effective i id (fun x => Data.bit (v x)) := h

theorem eff_pull {w v r : X → Data} (a : Effective i id w) (h : Effective i id v)
    (b : Effective i id r) : Effective i id (fun x => pull (w x) (v x) (r x)) :=
  eff_build (v := fun x j => get (v x) (get (r x) j)) a
    (eff_get (eff_old h) (eff_get (eff_old b) (eff_new i)))

end Matching.Scan.Limit
