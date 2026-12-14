import StarTest

/-! The fixed four-cell model of F a and curried words over unary inputs. -/
namespace Matching.MaskWord

abbrev M := Star.target
abbrev K := Star.symbolsUsed
abbrev O := Ty.atom 0
abbrev D := O ⇒ O
abbrev B := M.Base 0
abbrev U := B → B
abbrev a : B := M.interp O 1
abbrev F : U := M.interp D 2
abbrev blank : B := M.interp O 0
abbrev goal : B := F a
abbrev bare : B := fun _ => some ⟨.con 2,by
  change _ ∈ [Star.goalCode,.con 2,.con 1]
  simp⟩

def cells : List B := [a,goal,blank,bare]

theorem slot (i : Fin M.limit) : i = ⟨0,by exact Nat.zero_lt_succ _⟩ := by
  apply Fin.ext
  have h : i.val < 1 := i.isLt
  change i.val = 0
  omega

theorem by_cell (z : B) : z ∈ cells := by
  have e : z = fun _ => z ⟨0,by exact Nat.zero_lt_succ _⟩ := by
    funext i
    exact congrArg z (slot i)
  rw [e]
  cases z ⟨0,by exact Nat.zero_lt_succ _⟩ with
  | none => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | some c =>
    obtain ⟨c,h⟩ := c
    change c ∈ [Star.goalCode,.con 2,.con 1] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · apply List.mem_cons_of_mem
      apply List.mem_cons.mpr
      left
      funext i
      rw [slot i]
      rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_cons_self

theorem ag : a ≠ goal := by
  intro e
  have h : some (Code.con 1) = some Star.goalCode := congrArg (fun x => M.read x 0) e
  cases h

theorem ba : blank ≠ a := by
  intro e
  have h : none = some (Code.con 1) := congrArg (fun x => M.read x 0) e
  cases h

theorem bg : blank ≠ goal := by
  intro e
  have h : none = some Star.goalCode := congrArg (fun x => M.read x 0) e
  cases h

theorem other : F goal = blank ∧ F blank = blank ∧ F bare = blank := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> rw [slot i] <;> rfl

theorem mark (z : B) : F z = goal ↔ z = a := by
  have h := by_cell z
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact iff_of_true rfl rfl
  · rw [other.1]; exact iff_of_false bg (Ne.symm ag)
  · rw [other.2.1]; exact iff_of_false bg ba
  · rw [other.2.2]
    exact iff_of_false bg (by
      intro e
      have v : some (Code.con 2) = some (Code.con 1) := congrArg (fun x => M.read x 0) e
      cases v)

theorem no_mark (z : B) : F z ≠ a := by
  have h := by_cell z
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Ne.symm ag
  · rw [other.1]; exact ba
  · rw [other.2.1]; exact ba
  · rw [other.2.2]; exact ba

def T : Nat → Ty
  | 0 => D
  | n+1 => D ⇒ T n

abbrev Word (n : Nat) := M.Value (T n)
abbrev Vec (n : Nat) := Fin n → U
abbrev Tape (n : Nat) := List (Fin n)

variable {n : Nat}

def push {X : Type} (x : X) (xs : Fin n → X) (i : Fin (n+1)) : X := Fin.cases x xs i

theorem push_tail {X : Type} (xs : Fin (n+1) → X) :
    push (xs 0) (fun i => xs i.succ) = xs := by
  funext i
  cases i using Fin.cases <;> rfl

def feed : {n : Nat} → Word n → Vec n → U
  | 0, w, _ => w
  | n+1, w, x => feed (n := n) (w (x 0)) (fun i => x i.succ)

def build : {n : Nat} → (Vec n → U) → Word n
  | 0, v => v Fin.elim0
  | n+1, v => fun x => build (n := n) (fun xs => v (push x xs))

theorem feed_build (v : Vec n → U) (x : Vec n) : feed (build v) x = v x := by
  induction n with
  | zero =>
    have e : x = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [e]
    rfl
  | succ n ih =>
    simp only [build,feed,ih,push_tail]

def play {I : Type} (x : I → U) : List I → U
  | [] => id
  | i :: l => fun z => x i (play x l z)

theorem join {I : Type} (x : I → U) (l r : List I) (z : B) :
    play x (l ++ r) z = play x l (play x r z) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,play,ih]

theorem neutral {I : Type} (l : List I) (z : B) : play (fun _ => id) l z = z := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

def pureWord (l : Tape n) : Word n := build (fun x => play x l)

theorem pure_read (l : Tape n) (x : Vec n) : feed (pureWord l) x = play x l :=
  feed_build _ _

end Matching.MaskWord
