import MaskWordCount

/-! A single positive observation of a product of tests. -/
namespace Matching.MaskWord

variable {n : Nat}

def pick (p : Probe n) (f : U) (z : B) : Vec n := fun i =>
  if p.2 = some i then fun _ => z else if p.1 = i then f else id

def step (w : Word n) (p : Probe n) (f : U) : U :=
  fun z => feed w (pick p f z) z

def chain (w : Word n) : List (Probe n) → U
  | [] => F
  | p :: ps => step w p (chain w ps)

def check (l : Tape n) (w : Word n) := chain w (probes l) a

def power (f : U) : Nat → U
  | 0 => id
  | r+1 => fun z => f (power f r z)

theorem sum (f : U) (s t : Nat) (z : B) :
    power f (s+t) z = power f s (power f t z) := by
  induction s with
  | zero => rw [Nat.zero_add]; rfl
  | succ s ih => rw [Nat.succ_add]; exact congrArg f ih

theorem product (f : U) (s t : Nat) :
    power (power f s) t = power f (s*t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm (s*t) s]
    funext z
    rw [sum f s (s*t),← ih]
    rfl

theorem print_one (r : Nat) : power F r a = goal ↔ r = 1 := by
  cases r with
  | zero => exact iff_of_false ag (by decide)
  | succ r =>
    change F (power F r a) = goal ↔ _
    rw [mark]
    cases r with
    | zero => exact iff_of_true rfl rfl
    | succ r => exact iff_of_false (no_mark _) (by omega)

theorem count (p : Probe n) (l : Tape n) (f : U) :
    step (pureWord l) p f = power f (tally p l) := by
  funext z
  simp only [step,pure_read]
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases u : p.2 = some i
    · simp [tally,play,pick,u,power]
    · by_cases v : p.1 = i
      · simp only [play,ih,tally,ite_eq_right u,ite_eq_left v,power]
        simp only [pick,ite_eq_right u,ite_eq_left v]
      · simp only [play,ih,tally,ite_eq_right u,ite_eq_right v]
        simp only [pick,ite_eq_right u,ite_eq_right v,id]

theorem factors (ps : List (Probe n)) (l : Tape n) :
    ∃ r, chain (pureWord l) ps = power F r ∧
      (r = 1 ↔ ∀ p ∈ ps, tally p l = 1) := by
  induction ps with
  | nil => exact ⟨1,rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨r,e,u⟩ := ih
    refine ⟨r * tally p l,?_,?_⟩
    · rw [chain,count,e,product]
    · rw [List.forall_mem_cons,← u]
      exact ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_left h,Nat.eq_one_of_mul_eq_one_right h⟩,
        fun h => by rw [h.1,h.2]⟩

theorem prints {l w : Tape n} (h : l.Nodup) (sub : w ⊆ l) :
    check l (pureWord w) = goal ↔ w = l := by
  obtain ⟨r,e,u⟩ := factors (probes l) w
  rw [check,e,print_one,u]
  exact ⟨identified h sub,fun e => by subst w; exact all_one h⟩

end Matching.MaskWord
