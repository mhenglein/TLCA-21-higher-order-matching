import QFPlan

/-! # The open prefix and the accumulated score

Two evaluations suffice. A constant delimiter reads the prefix
with arbitrary earlier letters. With earlier letters erased,
identity delimiter and identity g, the score is an iterate of s.
Both statements hold over an arbitrary ground type.
-/

namespace Matching.Adversary.Five

inductive Event (C : Type) where
  | give (c : C)
  | take (c : C) (w : List Nat)

structure Test (C : Type) where
  pick : C → Bool
  ordered : Bool

variable {C A : Type}

def ScopedEvents (n : Nat) : List (Event C) → Prop
  | [] => True
  | .give _ :: l => ScopedEvents (n+1) l
  | .take _ w :: l => (∀ i ∈ w, i < n) ∧ ScopedEvents n l

def names (r : Test C) (n : Nat) : List (Event C) → List Nat
  | [] => []
  | .give c :: l =>
    if r.pick c then n :: names r (n+1) l else names r (n+1) l
  | .take .. :: l => names r n l

def calls (r : Test C) : List (Event C) → List Nat
  | [] => []
  | .give _ :: l => calls r l
  | .take c w :: l => if r.pick c then w ++ calls r l else calls r l

def next (r : Test C) (n : Nat) (l : List (Event C)) :=
  if r.ordered then (names r n l).head? else none

def times (s : U A) : Nat → U A
  | 0 => id
  | n+1 => fun x => s (times s n x)

theorem times_add (s : U A) (n m : Nat) (x : A) :
    times s (n + m) x = times s n (times s m x) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => simp only [Nat.succ_add,times,ih]

theorem times_mul (s : U A) (n m : Nat) :
    times (times s n) m = times s (n * m) := by
  induction m with
  | zero => rw [Nat.mul_zero]; rfl
  | succ m ih =>
    funext x
    rw [times,ih,Nat.mul_succ,Nat.add_comm,times_add]

def upto (i : Nat) (limit : Option Nat) : List Nat → Nat
  | [] => 0
  | x :: l => if some x = limit then 0 else
      if x = i then upto i limit l + 1 else upto i limit l

def factor (i : Nat) (limit : Option Nat) (w : List Nat) :=
  upto i limit w * upto i none w

def points (r : Test C) (n : Nat) : List (Event C) → Nat
  | [] => 1
  | .give c :: l =>
    if r.pick c then factor n (next r (n+1) l) (calls r l) * points r (n+1) l
    else points r (n+1) l
  | .take .. :: l => points r n l

abbrev Computation (A : Type) := U A → U A → U A → A

def before (b : U A → Computation A) (s : U A) (y : A) :=
  b s (constU y) (constU y) id

def both (b : U A → Computation A) (s : U A) (y : A) :=
  b (before b s) id (constU y) id

def bindMark (r : Test C) (c : C) (b : U A → Computation A) : Computation A :=
  fun g d s => if r.pick c then
    b (if r.ordered then g else id) id (constU (d (b id id id (both b s)))) id
  else b id g d s

def putAt (n : Nat) (p : Nat → U A) (h : U A) (i : Nat) :=
  if i = n then h else p i

def play (r : Test C) (x : A) (n : Nat) (p : Nat → U A) :
    List (Event C) → Computation A
  | [] => fun _ d s => d (s x)
  | .give c :: l => bindMark r c (fun h => play r x (n+1) (putAt n p h) l)
  | .take c w :: l => fun g d s =>
    let y := play r x n p l g d s
    if r.pick c then applyWord p w y else y

def window (n : Nat) (p : Nat → U A) (g : U A) (k : Option Nat) (i : Nat) :=
  if i < n then p i else if some i = k then g else id

theorem names_later (r : Test C) (n : Nat) (l : List (Event C)) :
    ∀ i ∈ names r n l, n ≤ i := by
  induction l generalizing n with
  | nil => simp [names]
  | cons e l ih =>
    cases e with
    | give c =>
      intro i h
      rw [names] at h
      split at h
      · rcases List.mem_cons.mp h with rfl|a
        · exact Nat.le_refl _
        · exact Nat.le_of_succ_le (ih _ i a)
      · exact Nat.le_of_succ_le (ih _ i h)
    | take => exact ih n

theorem apply_eq {p q : Nat → U A} {w : List Nat} (x : A)
    (h : ∀ i ∈ w, p i = q i) : applyWord p w x = applyWord q w x := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    rw [apply_cons,apply_cons,h f (.head _),ih (fun i e => h i (.tail _ e))]

theorem apply_id (w : List Nat) (x : A) : applyWord (fun _ => id) w x = x := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem window_give (r : Test C) (c : C) (p : Nat → U A) (g : U A)
    (n : Nat) (l : List (Event C)) (h : r.pick c = true) :
    window (n+1) (putAt n p (if r.ordered then g else id)) id (next r (n+1) l) =
    window n p g (next r n (.give c :: l)) := by
  funext i
  by_cases a : i < n
  · simp only [window, ite_eq_left a, ite_eq_left (Nat.lt_succ_of_lt a),putAt,ite_eq_right (Nat.ne_of_lt a)]
  · by_cases e : i = n
    · subst i
      cases b : r.ordered <;> simp [window,putAt,next,names,h,b]
    · have b : ¬i < n+1 := by omega
      cases t : r.ordered <;> simp [window,next,names,h,t,a,e,b]

theorem window_skip (r : Test C) (c : C) (p : Nat → U A) (g : U A)
    (n : Nat) (l : List (Event C)) (h : r.pick c = false) :
    window (n+1) (putAt n p id) g (next r (n+1) l) =
    window n p g (next r n (.give c :: l)) := by
  funext i
  by_cases a : i < n
  · simp only [window, ite_eq_left a, ite_eq_left (Nat.lt_succ_of_lt a),putAt,ite_eq_right (Nat.ne_of_lt a)]
  · by_cases e : i = n
    · subst i
      have ne : some n ≠ (names r (n+1) l).head? := by
        intro x
        have y := names_later r (n+1) l n (List.mem_of_mem_head? (show n ∈ _ from x.symm))
        omega
      cases b : r.ordered <;> simp [window,putAt,next,names,h,b,ne]
    · have b : ¬i < n+1 := by omega
      simp [window,next,names,h,a,b]

theorem play_prefix (r : Test C) (x : A) (n : Nat) (l : List (Event C))
    (h : ScopedEvents n l) (p : Nat → U A) (g s : U A) (y : A) :
    play r x n p l g (constU y) s =
      applyWord (window n p g (next r n l)) (calls r l) y := by
  induction l generalizing n p g s y with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | give c =>
      rw [play,bindMark,calls]
      cases b : r.pick c with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [ih (n+1) h,window_skip r c _ _ _ _ b]
      | true =>
        simp only [↓reduceIte]
        change play r x (n+1) _ l id (constU y) id = _
        rw [ih (n+1) h,window_give r c _ _ _ _ b]
    | take c w =>
      have q : next r n (.take c w :: l) = next r n l := rfl
      simp only [play,calls,q,ih n h.2]
      split
      · rw [apply_append]
        exact apply_eq _ (fun i m => by simp only [window,ite_eq_left (h.1 i m)])
      · rfl

theorem window_before (r : Test C) (n : Nat) (l : List (Event C)) (s : U A)
    (y : A) (w : List Nat) :
    applyWord (window (n+1) (putAt n (fun _ => id) s) (constU y) (next r (n+1) l)) w y =
      times s (upto n (next r (n+1) l) w) y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [apply_cons,upto]
    by_cases e : some a = next r (n+1) l
    · have g : n+1 ≤ a := by
        unfold next at e
        split at e
        · exact names_later r _ _ _ (List.mem_of_mem_head? e.symm)
        · cases e
      simp only [window,ite_eq_right (Nat.not_lt.mpr g),ite_eq_left e]
      rfl
    · by_cases v : a = n
      · subst a
        simp only [window, Nat.lt_succ_self,↓reduceIte,putAt,ite_eq_right e,times]
        exact congrArg s ih
      · simp only [window,putAt,ite_eq_right v,ite_eq_right e,ite_self,id_eq] at *
        exact ih

theorem window_both (n : Nat) (k : Option Nat) (s : U A) (y : A) (w : List Nat) :
    applyWord (window (n+1) (putAt n (fun _ => id) s) id k) w y =
      times s (upto n none w) y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [apply_cons,upto]
    by_cases h : a = n
    · subst a
      simp only [window,putAt,Nat.lt_succ_self,reduceCtorEq,↓reduceIte,times]
      exact congrArg s ih
    · simp only [window,putAt,ite_eq_right h,reduceCtorEq,↓reduceIte,ite_self,id_eq] at *
      exact ih

theorem both_times (r : Test C) (n : Nat) (l : List (Event C))
    (h : ScopedEvents (n+1) l) (x : A) (s : U A) :
    both (fun p => play r x (n+1) (putAt n (fun _ => id) p) l) s =
      times s (factor n (next r (n+1) l) (calls r l)) := by
  funext y
  have e : before (fun p => play r x (n+1) (putAt n (fun _ => id) p) l) s =
      times s (upto n (next r (n+1) l) (calls r l)) := by
    funext z
    dsimp only [before]
    rw [play_prefix _ _ _ _ h,window_before]
  simp only [both,e]
  rw [play_prefix _ _ _ _ h,window_both,times_mul]
  rfl

theorem play_score (r : Test C) (x : A) (n : Nat) (l : List (Event C))
    (h : ScopedEvents n l) (s : U A) :
    play r x n (fun _ => id) l id id s = times s (points r n l) x := by
  induction l generalizing s n with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | take c w => simp only [play,points,apply_id,ite_self,ih n h.2]
    | give c =>
      have pid : putAt (A := A) n (fun _ => id) id = fun _ => id := by
        funext i
        simp [putAt]
      rw [play,bindMark,points]
      cases b : r.pick c with
      | false => simpa only [Bool.false_eq_true,↓reduceIte,pid] using ih (n+1) h s
      | true =>
        simp only [↓reduceIte,ite_self,id_eq,pid]
        rw [play_prefix _ _ (n+1) _ h]
        have z : window (n+1) (fun _ => @id A) id (next r (n+1) l) = fun _ => id := by
          funext i
          simp [window]
        rw [z,apply_id,both_times _ _ _ h,ih (n+1) h,times_mul]

theorem times_succ (n x : Nat) : times Nat.succ n x = x + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [times,ih,Nat.add_succ]

end Matching.Adversary.Five
