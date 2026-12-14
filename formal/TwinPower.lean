import TwinMatch

namespace Matching.Twin

def pow (f : α → α) : Nat → α → α
  | 0 => id
  | n+1 => fun x => f (pow f n x)

def pl : Word → Nat
  | [] => 0
  | true :: w => pl w + 1
  | false :: w => pl w

def qr : Word → Nat
  | [] => 0
  | false :: w => qr w + 1
  | true :: w => qr w

def front : Word → Nat
  | [] | false :: _ => 0
  | true :: w => front w + 1

theorem pow_add (f : α → α) (m n : Nat) (x : α) :
    pow f (m+n) x = pow f m (pow f n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact congrArg f ih

theorem pow_mul (f : α → α) (m n : Nat) (x : α) :
    pow (pow f m) n x = pow f (m*n) x := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (m*n),pow_add f]; exact congrArg (pow f m) ih

theorem pow_left (p : α → α) (x : α) (w : Word) :
    applyW p id x w = pow p (pl w) x := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    cases j
    · exact ih
    · exact congrArg p ih

theorem pow_right (q : α → α) (x : α) (w : Word) :
    applyW id q x w = pow q (qr w) x := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    cases j
    · exact congrArg q ih
    · exact ih

theorem reset (p : α → α) (x z : α) (w : Word) (m : 0 < qr w) :
    applyW p (fun _ => z) x w = pow p (front w) z := by
  induction w with
  | nil => cases m
  | cons j w ih =>
    cases j
    · rfl
    · exact congrArg p (ih m)

def times (h : α → α) (f : (α → α) → (α → α) → α) :=
  f id (fun z => f h (fun _ => z))

theorem product (h : α → α) (x : α) (w : Word) :
    times h (fun p q => applyW p q x w) = pow h (front w * qr w) x := by
  simp only [times,pow_right]
  cases e : qr w with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n =>
    have p : (fun z => applyW h (fun _ => z) x w) = pow h (front w) :=
      funext fun z => reset h x z w (e ▸ Nat.succ_pos n)
    rw [p,pow_mul]

end Matching.Twin
