import OrderWordDrop
import MeetNumeral

/-! Compress one reading by storing the entire word at one letter.
The other letters become identity. -/
namespace Matching.OrderWord

open Rows Star Meet

variable {F : Frame} {K : Sig} {d i n : Nat} {h : 2 ≤ d} {c : Code}
  {x y : F.Base i} {I : Type} [DecidableEq I] {l : List I} {f : I → F.Value (U i)}

theorem count_cost {j : I} (ne : f j ≠ (fun a => a)) :
    l.count j ≤ cost F i f l := by
  classical
  let p (u : I) := decide (f u ≠ (fun a => a))
  rw [← List.count_filter (p := p) (decide_eq_true ne)]
  exact List.count_le_length

omit [DecidableEq I] in
theorem unchanged_end (l : List I) (e : ∀ j ∈ l, f j = (fun a => a)) :
    play F i f l x = x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [play,e j List.mem_cons_self]
    exact ih (fun k m => e k (List.mem_cons_of_mem _ m))

theorem repeat_all (fit : 3 ≤ d) (ok : ∀ j, Inside F K h (U i) (f j))
    (vx : Inside F K h (.atom i) x) (often : ∀ j ∈ l, ht c ≤ l.count j) (k : Nat) :
    F.read (iter F i (play F i f l) (k+1) x) n = some c ↔
      F.read (play F i f l x) n = some c := by
  let y := iter F i (play F i f l) k x
  have vy : Inside F K h (.atom i) y := by
    unfold y
    induction k with
    | zero => exact vx
    | succ _ ih => exact play_in ok ih _
  by_cases z : ∀ j ∈ l, f j = (fun a => a)
  · have r : y = x := by
      clear vy
      unfold y
      induction k with
      | zero => rfl
      | succ k ih => exact (unchanged_end l z).trans ih
    change F.read (play F i f l y) n = some c ↔ _
    rw [r]
  have a : ht c ≤ cost F i f l := by
    apply Nat.le_of_not_lt
    intro t
    apply z
    intro j m
    exact Classical.byContradiction (fun ne =>
      Nat.not_lt_of_ge (Nat.le_trans (often _ m) (count_cost ne)) t)
  constructor
  · intro p
    exact Classical.byContradiction (fun g => Nat.not_lt_of_ge a (sensitive fit ok vy vx p g))
  · intro p
    exact Classical.byContradiction (fun g => Nat.not_lt_of_ge a (sensitive fit ok vx vy p g))

def pack (F : Frame) (i : Nat) (f : I → F.Value (U i)) (l : List I) (j k : I) :
    F.Value (U i) := @ite (F.Base i → F.Base i) (k = j) _ (play F i f l) (fun a => a)

theorem packed (l w : List I) (j : I) :
    play F i (pack F i f l j) w x = iter F i (play F i f l) (w.count j) x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [play,ih,List.count_cons,pack]
    simp only [beq_iff_eq]
    by_cases e : a = j
    · erw [ite_eq_left e,ite_eq_left e]; rfl
    · erw [ite_eq_right e,ite_eq_right e]; rfl

def OneLetter (l : List I) (H : Nat) :=
  ∃ j ∈ l, ∀ (F : Frame) (K : Sig) (d i n : Nat) (h : 2 ≤ d), 3 ≤ d →
    ∀ (f : I → F.Value (U i)), (∀ k, Inside F K h (U i) (f k)) →
    ∀ x : F.Base i, Inside F K h (.atom i) x → ∀ c, ht c ≤ H →
      (F.read (play F i (pack F i f l j) l x) n = some c ↔ F.read (play F i f l x) n = some c)

theorem one_letter {H : Nat} (pos : l ≠ [])
    (gap : (∃ j, l.count j = 1) ∨ (∀ j ∈ l, H ≤ l.count j)) : OneLetter l H := by
  rcases gap with ⟨j,u⟩ | w
  · refine ⟨j,List.count_pos_iff.mp (by rw [u]; decide),?_⟩
    intro F K d i n h fit f ok x vx c b
    rw [packed,u]
    rfl
  · let j := l.head pos
    have m : j ∈ l := List.head_mem pos
    have a := List.count_pos_iff.mpr m
    refine ⟨j,m,?_⟩
    intro F K d i n h fit f ok x vx c b
    rw [packed]
    cases r : l.count j with
    | zero => omega
    | succ k => exact repeat_all fit ok vx (fun v e => Nat.le_trans b (w v e)) k

theorem shallow (pos : l ≠ []) : OneLetter l 2 := by
  apply one_letter pos
  by_cases p : ∃ j, l.count j = 1
  · exact .inl p
  right
  intro j u
  have a := List.count_pos_iff.mpr u
  have b : l.count j ≠ 1 := fun e => p ⟨j,e⟩
  omega

end Matching.OrderWord
