import Init

/-! # Two finite games recognize accepting queue runs -/

/-! A finite choice argument. If the decision for one colour depends
only on which positions have that colour, and each constant input
chooses its own colour, the same position decides every input. -/
namespace Matching.Adversary.Colours

abbrev Hue := Fin 3
abbrev Pattern (n : Nat) := Fin n → Hue

variable {n : Nat} {f : Pattern n → Hue}

structure Law (f : Pattern n → Hue) : Prop where
  agrees : ∀ c, f (fun _ => c) = c
  depends : ∀ u v c, f u = c → (∀ i, u i = c ↔ v i = c) → f v = c

def seen (f : Pattern n → Hue) (u : Pattern n) (i : Fin n) := u i = f u

theorem Law.in_range (h : Law f) (u : Pattern n) : ∃ i, seen f u i := by
  apply Classical.byContradiction
  intro e
  have other : ∀ i : Hue, ∃ j, j ≠ i := by decide
  obtain ⟨b,k⟩ := other (f u)
  have a := h.depends u (fun _ => b) (f u) rfl (fun i =>
    ⟨fun p => (e ⟨i,p⟩).elim,fun p => (k p).elim⟩)
  exact k ((h.agrees _).symm.trans a)

theorem Law.different (h : Law f) (u v : Pattern n) (ne : f u ≠ f v) :
    ∃ i, seen f u i ∧ seen f v i := by
  apply Classical.byContradiction
  intro e
  have other : ∀ i j : Hue, ∃ k, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨b,p,q⟩ := other (f u) (f v)
  let w : Pattern n := fun i => if u i = f u then f u else if v i = f v then f v else b
  have x := h.depends u w (f u) rfl (by
    intro i
    unfold w
    by_cases k : u i = f u
    · simp [k]
    · rw [ite_eq_right k]; split
      · exact iff_of_false k ne.symm
      · exact iff_of_false k p)
  have y := h.depends v w (f v) rfl (by
    intro i
    unfold w
    by_cases k : u i = f u
    · have l : v i ≠ f v := fun r => e ⟨i,k,r⟩
      simp [k,l,ne]
    · simp [k,q])
  exact ne (x.symm.trans y)

theorem Law.intersect (h : Law f) (u v : Pattern n) :
    ∃ i, seen f u i ∧ seen f v i := by
  by_cases p : f u = f v
  · have other : ∀ i : Hue, ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i := by decide
    obtain ⟨j,k,d,a,b⟩ := other (f u)
    let w : Pattern n := fun i => if u i = f u then j else k
    have e : f w ≠ f u := by
      obtain ⟨i,r⟩ := h.in_range w
      rw [← show w i = f w from r]
      unfold w
      split
      · exact a
      · exact b
    obtain ⟨i,l,r⟩ := h.different u w e.symm
    have t : f w = j := by
      rw [← show w i = f w from r]
      exact ite_eq_left l
    obtain ⟨m,x,y⟩ := h.different v w (p ▸ e.symm)
    exact ⟨m,by
      by_cases u' : u m = f u
      · exact u'
      · exact (d (t.symm.trans ((show w m = f w from y).symm.trans (ite_eq_right u')))).elim,x⟩
  · exact h.different u v p

theorem Law.refine (h : Law f) (u v : Pattern n) :
    ∃ w, ∀ i, seen f w i → seen f u i ∧ seen f v i := by
  let w : Pattern n := fun i =>
    if u i = f u then (if v i = f v then 0 else 1) else 2
  obtain ⟨i,x,y⟩ := h.intersect u w
  obtain ⟨j,r,t⟩ := h.intersect v w
  have a : f w ≠ 2 := by
    rw [← show w i = f w from y]
    unfold w
    rw [ite_eq_left (show u i = f u from x)]
    split <;> decide
  have b : f w ≠ 1 := by
    rw [← show w j = f w from t]
    unfold w
    rw [ite_eq_left (show v j = f v from r)]
    split <;> decide
  refine ⟨w,fun k p => ?_⟩
  change w k = f w at p
  unfold w at p
  split at p
  · next i =>
    split at p
    · next j => exact ⟨i,j⟩
    · exact (b p.symm).elim
  · exact (a p.symm).elim

theorem position (h : Law f) : ∃ i, ∀ u, f u = u i := by
  apply Classical.byContradiction
  intro bad
  have hide (xs : List (Fin n)) : ∃ u, ∀ i ∈ xs, ¬ seen f u i := by
    induction xs with
    | nil => exact ⟨fun _ => 0,fun _ k => nomatch k⟩
    | cons i xs ih =>
      obtain ⟨u,p⟩ := ih
      obtain ⟨v,q⟩ := Classical.not_forall.mp (show ¬ ∀ u, f u = u i from fun r => bad ⟨i,r⟩)
      obtain ⟨w,r⟩ := h.refine u v
      refine ⟨w,fun j k t => ?_⟩
      rcases List.mem_cons.mp k with k|k
      · subst j
        exact q (Eq.symm (r _ t).2)
      · exact p _ k (r _ t).1
  obtain ⟨u,p⟩ := hide (List.finRange n)
  obtain ⟨i,k⟩ := h.in_range u
  exact p i (List.mem_finRange _) k

end Matching.Adversary.Colours

/-! A plan is shared by all interpretations. Only writes introduce fresh positions. -/
namespace Matching.Adversary.Queue

open Colours (Hue Pattern)

inductive Plan : Nat → Type where
  | stop {n} : Plan n
  | write {n} (b : Bool) (w : Plan (n+1)) : Plan n
  | read {n} (j : Fin n) (w : Plan n) : Plan n

variable {n : Nat}

def extendBy {α : Type} (m : α) (x : Fin n → α) : Fin (n+1) → α :=
  fun i => Fin.cases (motive := fun _ => α) m x i

theorem extend_tail {α : Type} (x : Fin (n+1) → α) :
    extendBy (x 0) (fun i : Fin n => x i.succ) = x := by
  funext i
  cases i using Fin.cases <;> rfl

structure Game (α : Type) where
  start : α
  ok : α → Bool
  put : α → Bool → Bool → Hue × α
  get : α → Hue → α

variable {α : Type}

def wins (g : Game α) : {n : Nat} → Plan n → α → Pattern n → Prop
  | _, .stop, s, _ => g.ok s = true
  | _, .write b w, s, u => ∀ d : Bool,
      wins g w (g.put s b d).2 (extendBy (g.put s b d).1 u)
  | _, .read j w, s, u => wins g w (g.get s (u j)) u

def won (g : Game α) (p : Plan 0) := wins g p g.start Fin.elim0

end Matching.Adversary.Queue

/-! One cut through the sequence of writes. For every possible cut,
a write reports the two bits at its incident boundaries. Reading an
edge must agree with the current boundary on its left. -/
namespace Matching.Adversary.Queue

open Colours (Hue Pattern)

abbrev Cursor := Option (Bool × Bool)

def mark (a b : Bool) : Hue := if a then 2 else if b then 1 else 0
def leftBit (i : Hue) : Bool := decide (i = 2)
def rightBit (i : Hue) : Bool := decide (i ≠ 0)

theorem mark_bits : ∀ a b : Bool, (a = true → b = true) →
    leftBit (mark a b) = a ∧ rightBit (mark a b) = b := by decide

def fifoPut : Cursor → Bool → Bool → Hue × Cursor
  | none, _, _ => (0,none)
  | some (t,h), _, d => (mark t (t || d),some (t || d,h))

def fifoGet : Cursor → Hue → Cursor
  | none, _ => none
  | some (t,h), i => if leftBit i = h then some (t,rightBit i) else none

def fifo : Game Cursor :=
  ⟨some (false,false),fun s => match s with
    | none => false
    | some (t,h) => t == h, fifoPut, fifoGet⟩

variable {n : Nat}

theorem dead (w : Plan n) (u : Pattern n) : ¬ wins fifo w none u := by
  induction w with
  | stop => exact Bool.false_ne_true
  | read j w ih => exact ih u
  | write b w ih => exact fun k => ih (extendBy 0 u) (k false)

def bit (c i : Nat) : Bool := decide (i < c)

def tags (n c : Nat) : Pattern n :=
  fun j => mark (bit c (j.val+1)) (bit c j.val)

def cursors (c k : Nat) : Cursor := some (bit c 0,bit c k)

def ordered (w : Plan n) (k : Nat) :=
  ∀ c, c ≤ n → wins fifo w (cursors c k) (tags n c)

theorem tag_bits (c : Nat) (i : Fin n) :
    leftBit (tags n c i) = bit c (i.val+1) ∧ rightBit (tags n c i) = bit c i.val := by
  apply mark_bits
  simp only [bit,decide_eq_true_eq]
  omega

theorem reading (w : Plan n) (j : Fin n) (c k : Nat) :
    wins fifo (.read j w) (cursors c k) (tags n c) ↔
      bit c (j.val+1) = bit c k ∧ wins fifo w (cursors c j.val) (tags n c) := by
  rw [wins]
  change wins fifo w (fifoGet (some (bit c 0,bit c k)) (tags n c j)) _ ↔ _
  rw [fifoGet,(tag_bits c j).1,(tag_bits c j).2]
  split
  · next h => exact ⟨fun r => ⟨h,r⟩,fun r => r.2⟩
  · next h => exact ⟨fun r => (dead _ _ r).elim,fun r => (h r.1).elim⟩

theorem separate {k l : Nat} (a : k ≤ n) (b : l ≤ n)
    (h : ∀ c, c ≤ n → bit c k = bit c l) : k = l := by
  have x := h k a
  have y := h l b
  simp [bit] at x y
  omega

theorem ordered_read (w : Plan n) (j : Fin n) (k : Nat) (b : k ≤ n) :
    ordered (.read j w) k ↔ j.val + 1 = k ∧ ordered w j.val := by
  constructor
  · intro p
    have h (c) (a : c ≤ n) := (reading _ _ _ _).mp (p c a)
    exact ⟨separate j.isLt b (fun c a => (h c a).1),fun c a => (h c a).2⟩
  · rintro ⟨rfl,p⟩ c a
    exact (reading _ _ _ _).mpr ⟨rfl,p c a⟩

theorem ordered_stop (k : Nat) (b : k ≤ n) :
    ordered (.stop (n := n)) k ↔ k = 0 := by
  constructor
  · intro h
    apply separate b (Nat.zero_le n)
    intro c m
    have p : (bit c 0 == bit c k) = true := h c m
    exact (eq_of_beq p).symm
  · rintro rfl c _
    change (bit c 0 == bit c 0) = true
    exact beq_self_eq_true _

end Matching.Adversary.Queue

/-! Extending the write history by one edge either leaves all bits
zero, or increments the length of the final run of ones. -/
namespace Matching.Adversary.Queue

open Colours (Pattern)
variable {n : Nat}

def nextCut (c : Nat) (d : Bool) := if bit c 0 || d then c + 1 else 0

theorem next_tail (c : Nat) (d : Bool) :
    bit (nextCut c d) 0 = (bit c 0 || d) := by
  unfold nextCut
  split
  · next h => rw [h]; simp [bit]
  · next h => exact (Bool.eq_false_iff.mpr h).symm

theorem next_bit (c : Nat) (d : Bool) (i : Nat) :
    bit (nextCut c d) (i+1) = bit c i := by
  unfold nextCut
  split
  · simp [bit]
  · next h =>
    simp [bit] at h
    simp [bit,h.1]

theorem next_tags (c : Nat) (d : Bool) :
    tags (n+1) (nextCut c d) = extendBy (mark (bit c 0) (bit c 0 || d)) (tags n c) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change mark (bit _ (0+1)) (bit _ 0) = mark _ _
    rw [next_tail,next_bit]
  | succ i =>
    change mark (bit _ (i.val+1+1)) (bit _ (i.val+1)) = mark _ _
    rw [next_bit,next_bit]

theorem writing (w : Plan (n+1)) (b : Bool) (c k : Nat) :
    wins fifo (.write b w) (cursors c k) (tags n c) ↔
      ∀ d, wins fifo w (cursors (nextCut c d) (k+1)) (tags (n+1) (nextCut c d)) := by
  rw [wins]
  apply forall_congr'
  intro d
  rw [cursors,cursors,next_tags,next_tail,next_bit]
  rfl

theorem ordered_write (w : Plan (n+1)) (b : Bool) (k : Nat) :
    ordered (.write b w) k ↔ ordered w (k+1) := by
  constructor
  · intro h c a
    cases c with
    | zero => exact (writing _ _ _ _).mp (h 0 (Nat.zero_le _)) false
    | succ c =>
      have p := (writing _ _ _ _).mp (h c (by omega)) true
      simpa [nextCut] using p
  · intro h c a
    apply (writing _ _ _ _).mpr
    intro d
    apply h
    unfold nextCut
    split <;> omega

theorem ordered_empty (w : Plan 0) : ordered w 0 ↔ won fifo w := by
  have e : tags 0 0 = Fin.elim0 := by funext i; exact Fin.elim0 i
  constructor
  · intro p
    have r := p 0 (by omega)
    rw [e] at r
    exact r
  · intro p c h
    obtain rfl : c = 0 := by omega
    rw [e]
    exact p

end Matching.Adversary.Queue

/-! A deterministic finite controller monitors pushes and pops of a
binary FIFO queue. The choice of action and of the pushed bit is free.
Runs must finish in an accepting state with the queue empty. -/
namespace Matching.Adversary.Queue

open Colours (Pattern)

structure Machine (m : Nat) where
  start : Fin m
  final : Fin m → Bool
  put : Fin m → Bool → Fin m
  get : Fin m → Bool → Fin m

variable {m n : Nat}

inductive Runs (M : Machine m) : Fin m → List Bool → Prop where
  | stop {s} : M.final s = true → Runs M s []
  | put {s q} (b : Bool) : Runs M (M.put s b) (q ++ [b]) → Runs M s q
  | get {s q b} : Runs M (M.get s b) q → Runs M s (b :: q)

def acceptsQueue (M : Machine m) := Runs M M.start []

def dataGame (M : Machine m) : Game (Fin m) :=
  ⟨M.start,M.final,fun s b _ => (mark false b,M.put s b),fun s i => M.get s (rightBit i)⟩

/-- Position zero is the most recent write. Only the prefix up to
the queue length matters when interpreting data at pending positions. -/
structure Stored (u : Pattern n) (q : List Bool) : Prop where
  bound : q.length ≤ n
  atPos : ∀ i : Fin n, i.val < q.length → q.reverse[i.val]? = some (rightBit (u i))

variable {u : Pattern n} {q : List Bool} {b : Bool}

theorem Stored.push (r : Stored u q) (b : Bool) :
    Stored (extendBy (mark false b) u) (q ++ [b]) := by
  constructor
  · simpa using Nat.succ_le_succ r.bound
  · intro i h
    rw [List.reverse_append]
    cases i using Fin.cases with
    | zero => cases b <;> rfl
    | succ i =>
      change q.reverse[i.val]? = some (rightBit (u i))
      apply r.atPos
      simpa using h

theorem Stored.pop (r : Stored u (b :: q)) : Stored u q := by
  constructor
  · exact Nat.le_of_succ_le r.bound
  · intro i h
    have p := r.atPos i (by simpa using Nat.lt_succ_of_lt h)
    rw [List.reverse_cons,List.getElem?_append_left (by simpa using h)] at p
    exact p

theorem Stored.first (r : Stored u (b :: q)) (j : Fin n) (e : j.val = q.length) :
    rightBit (u j) = b := by
  have p := r.atPos j (by simp [e])
  rw [List.reverse_cons,List.getElem?_append_right (by simp [e])] at p
  simpa [e] using p.symm

theorem data_write (M : Machine m) (w : Plan (n+1)) (s : Fin m) (b : Bool) :
    wins (dataGame M) (.write b w) s u ↔
      wins (dataGame M) w (M.put s b) (extendBy (mark false b) u) :=
  ⟨fun h => h false,fun h _ => h⟩

theorem data_read (M : Machine m) (w : Plan n) (s : Fin m) (j : Fin n) :
    wins (dataGame M) (.read j w) s u ↔ wins (dataGame M) w (M.get s (rightBit (u j))) u :=
  Iff.rfl

end Matching.Adversary.Queue

/-! The finite controller and the three-colour order game have a
common plan exactly when the queue machine has an accepting run. -/
namespace Matching.Adversary.Queue

open Colours (Pattern)

variable {m n : Nat} (M : Machine m) {s : Fin m} {q : List Bool}

theorem sound (w : Plan n) (u : Pattern n) (r : Stored u q)
    (a : ordered w q.length) (d : wins (dataGame M) w s u) : Runs M s q := by
  induction w generalizing s q with
  | stop =>
    have h := (ordered_stop _ r.bound).mp a
    obtain rfl := List.length_eq_zero_iff.mp h
    exact .stop d
  | write b w ih =>
    apply Runs.put b
    apply ih _ (r.push b) _ ((data_write _ _ _ _).mp d)
    simpa using (ordered_write _ _ _).mp a
  | read j w ih =>
    obtain ⟨h,o⟩ := (ordered_read _ _ _ r.bound).mp a
    cases q with
    | nil => cases h
    | cons b q =>
      have e := Nat.succ.inj h
      have l := (data_read _ _ _ _).mp d
      rw [r.first j e] at l
      rw [e] at o
      exact .get (ih u r.pop o l)

theorem completePlan (run : Runs M s q) (u : Pattern n) (r : Stored u q) :
    ∃ w, ordered w q.length ∧ wins (dataGame M) w s u := by
  induction run generalizing n with
  | stop k => exact ⟨.stop,(ordered_stop _ r.bound).mpr rfl,k⟩
  | put b _ ih =>
    obtain ⟨w,h,d⟩ := ih _ (r.push b)
    exact ⟨.write b w,(ordered_write _ _ _).mpr (by simpa using h),(data_write _ _ _ _).mpr d⟩
  | @get s q b _ ih =>
    let j : Fin n := ⟨q.length,r.bound⟩
    obtain ⟨w,h,d⟩ := ih u r.pop
    refine ⟨.read j w,(ordered_read _ _ _ r.bound).mpr ⟨rfl,h⟩,(data_read _ _ _ _).mpr ?_⟩
    rw [r.first j rfl]
    exact d

theorem commonPlan : acceptsQueue M ↔ ∃ w, won fifo w ∧ won (dataGame M) w := by
  have r : Stored (n := 0) Fin.elim0 [] := ⟨Nat.zero_le _,fun i => Fin.elim0 i⟩
  constructor
  · intro a
    obtain ⟨w,h,d⟩ := completePlan M a _ r
    exact ⟨w,(ordered_empty _).mp h,d⟩
  · rintro ⟨w,h,d⟩
    exact sound M w _ r ((ordered_empty _).mpr h) d

end Matching.Adversary.Queue

/-! Separate the five cursor positions from the control state encodings. -/
namespace Matching.Adversary.Queue

structure Representation (α : Type) (N : Nat) where
  pack : α → Fin N
  unpack : Fin N → α
  left : ∀ x, unpack (pack x) = x

variable {m : Nat}

def index : Cursor → Fin 5
  | none => 0
  | some (false,false) => 1
  | some (false,true) => 2
  | some (true,false) => 3
  | some (true,true) => 4

def decodeCursor : Nat → Cursor
  | 1 => some (false,false)
  | 2 => some (false,true)
  | 3 => some (true,false)
  | 4 => some (true,true)
  | _ => none

def fifoRep (m : Nat) : Representation Cursor (m+5) where
  pack x := (index x).castLE (by omega)
  unpack i := decodeCursor i.val
  left x := by
    rcases x with _|⟨a,b⟩
    · rfl
    · cases a <;> cases b <;> rfl

def dataRep (M : Machine m) : Representation (Fin m) (m+5) where
  pack x := x.castAdd 5
  unpack i := if h : i.val < m then ⟨i.val,h⟩ else M.start
  left x := by simp

end Matching.Adversary.Queue
