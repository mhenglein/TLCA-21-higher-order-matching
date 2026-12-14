import AdvHidden

/-! Quantitative failures for independent testing on one fixed pair of
signals. Parity needs full arity even as an intersection of necessary
tests. A union of boxes needs exponentially many boxes. -/
namespace Matching.Adversary.Parity

open Hidden Trim

variable {n : Nat}
abbrev Tape (n : Nat) := Fin n → Bool

def sum : {n : Nat} → Tape n → Bool
  | 0, _ => false
  | n+1, u => Bool.xor (u 0) (sum (n := n) (fun j => u j.succ))

def accepts (u : Tape n) : Prop :=
  Conv (sub (supply u empty) (test (fun v => !(sum v)))) target

theorem accepts_iff (u : Tape n) : accepts u ↔ sum u = false := by
  rw [accepts,realizes]
  simp

def set (u : Tape n) (i : Fin n) (b : Bool) : Tape n :=
  fun j => if j = i then b else u j

theorem change (u : Tape n) (i : Fin n) (b : Bool) :
    sum (set u i b) = if b = u i then sum u else !(sum u) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [sum,sum]
      simp only [set,if_true,Fin.succ_ne_zero,if_false]
      cases b <;> cases u 0 <;> cases sum (n := n) (fun j => u j.succ) <;> rfl
    | succ i =>
      let w : Tape n := fun j => u j.succ
      have h : (fun j : Fin n => set u i.succ b j.succ) = set w i b := by
        funext j
        simp [set,w]
      rw [sum,h,ih,sum]
      have k : set u i.succ b 0 = u 0 := if_neg (Fin.succ_ne_zero i).symm
      rw [k]
      change (u 0 ^^ (if b = w i then sum w else !(sum w))) =
        if b = w i then (u 0 ^^ sum w) else !(u 0 ^^ sum w)
      split <;> cases u 0 <;> cases sum w <;> rfl

/-- Every necessary test that omits even one coordinate accepts everything. -/
theorem proper (P : Tape n → Prop) (i : Fin n)
    (necessary : ∀ u, accepts u → P u)
    (skips : ∀ u b, P (set u i b) → P u) : ∀ u, P u := by
  intro u
  cases h : sum u with
  | false => exact necessary u ((accepts_iff _).mpr h)
  | true =>
    apply skips u (!(u i))
    apply necessary
    rw [accepts_iff,change,h]
    cases u i <;> rfl

def Box (P : Tape n → Prop) :=
  ∀ u v, P u → P v → ∀ i, P (set u i (v i))

theorem singleton (P : Tape n → Prop) (box : Box P)
    (sound : ∀ u, P u → accepts u) {u v} (p : P u) (q : P v) : u = v := by
  funext i
  have h := (accepts_iff _).mp (sound _ (box u v p q i))
  rw [change,(accepts_iff _).mp (sound _ p)] at h
  split at h
  · next e => exact e.symm
  · cases h

def even (u : Tape n) : Tape (n+1) := prepend (sum u) u

theorem passes (u : Tape n) : accepts (even u) := by
  rw [accepts_iff]
  change (sum u ^^ sum u) = false
  cases sum u <;> rfl

/-- At length n+1 one needs at least one distinct box per n-bit tape. -/
theorem cover {I : Type} (P : I → Tape (n+1) → Prop) (box : ∀ i, Box (P i))
    (exactly : ∀ u, accepts u ↔ ∃ j, P j u) :
    ∃ f : Tape n → I, ∀ u v, f u = f v → u = v := by
  have h (u : Tape n) := (exactly _).mp (passes u)
  let f (u : Tape n) := Classical.choose (h u)
  refine ⟨f,?_⟩
  intro u v m
  have q : P (f u) (even v) := by rw [m]; exact Classical.choose_spec (h v)
  have e := singleton (P (f u)) (box _) (fun t p => (exactly t).mpr ⟨_,p⟩)
    (Classical.choose_spec (h u)) q
  funext j
  exact congrFun e j.succ

theorem odd (k : Nat) : sum (n := 2*k+1) (fun _ => true) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,sum,sum,ih]
    rfl

/-- Redirection may change many positions at once. Keeping all successes
requires every position to be read when the length is odd. -/
theorem no_merge (k : Nat) (f : Fin (2*k+1) → Fin (2*k+1))
    (preserve : ∀ u, accepts u → accepts (u ∘ f)) :
    ∀ j, ∃ i, f i = j := by
  intro j
  apply Classical.byContradiction
  intro h
  let t : Tape (2*k+1) := fun _ => true
  have e : set t j false ∘ f = t := by
    funext i
    exact if_neg (fun y => h ⟨i,y⟩)
  have p : accepts (set t j false) := by
    rw [accepts_iff,change,odd]
    rfl
  have s := preserve _ p
  rw [e,accepts_iff,odd] at s
  cases s

end Matching.Adversary.Parity
