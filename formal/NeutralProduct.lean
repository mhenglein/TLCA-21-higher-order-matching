import NeutralTree

/-! Evaluate all the binary bodies in the actual prefix. One defect at
any of the 2^n leaves changes success to failure. -/
namespace Matching.Neutral.Branch

open Star

variable {n : Nat}

def paths : (n : Nat) → List (Path n)
  | 0 => [.nil]
  | n+1 => (paths n).map (.step false) ++ (paths n).map (.step true)

theorem count (n : Nat) : (paths n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [paths,ih,Nat.pow_succ,Nat.mul_two]

theorem once (n : Nat) : (paths n).Nodup := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    have each (b : Bool) : ((paths n).map (Path.step b)).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun {_ _} h e => h (Path.step.inj e).2) ih)
    refine List.nodup_append.mpr ⟨each _,each _,?_⟩
    rintro s g _ k rfl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
    obtain ⟨_,_,q⟩ := List.mem_map.mp k
    cases q

theorem covers (s : Path n) : s ∈ paths n := by
  induction s with
  | nil => exact List.mem_cons_self
  | step b s ih => cases b <;> simp [paths,ih]

def weight : (n : Nat) → (Path n → Bool) → Nat
  | 0, w => if w .nil then 2 else 1
  | n+1, w => weight n (fun s => w (.step true s)) * weight n (fun s => w (.step false s))

def power (g : V D) : Nat → A → A
  | 0, v => v
  | n+1, v => g (power g n v)

theorem add (g : V D) (k l : Nat) (v : A) :
    power g (k+l) v = power g k (power g l v) := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add,power,ih]; rfl

theorem mul (g : V D) (k l : Nat) (v : A) :
    power (power g k) l v = power g (k*l) v := by
  induction l with
  | zero => rw [Nat.mul_zero]; rfl
  | succ l ih =>
    change power g k (power (power g k) l v) = _
    erw [Nat.mul_succ,Nat.add_comm,add,ih]

theorem product (w : Path n → Bool) (g : V D) (v : A) :
    norm n (wval n w g v) = power g (weight n w) v := by
  induction n generalizing g v with
  | zero =>
    change eval target.interp (extend v (extend g target.env))
      (if w .nil then (.app (.var (.vs .vz)) (.app (.var (.vs .vz)) (.var .vz)) :
        Tm [O,D] O) else .app (.var (.vs .vz)) (.var .vz)) = _
    cases e : w .nil <;> simp only [weight,e] <;> rfl
  | succ n ih =>
    erw [fold_eq]
    have r : (fun z => norm n (wval (n+1) w g v rgt one z)) =
        power g (weight n (fun s => w (.step true s))) := by
      funext z
      erw [build_eq,node_right,ih]
    erw [r,build_eq,node_left,ih,mul]
    rfl

def clean (n : Nat) : Path n → Bool := fun _ => false
def flip (s : Path n) : Path n → Bool := fun t => decide (s = t)

theorem all_one (n : Nat) : weight n (clean n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change weight n (clean n) * weight n (clean n) = _
    rw [ih]

theorem single_two (s : Path n) : weight n (flip s) = 2 := by
  induction s with
  | nil => rfl
  | @step n b s ih =>
    have eq (k : Bool) : (fun t => flip (.step b s) (.step k t)) =
        if b = k then flip s else clean n := by
      funext t
      by_cases p : b = k <;> simp [flip,p,clean]
    rw [weight,eq,eq]
    cases b <;> simp [ih,all_one]

theorem original (n : Nat) : Conv (result (tree (clean n))) sample.rhs := by
  apply (solution _).mpr
  erw [tree_eq,product,all_one]
  rfl

theorem failed (s : Path n) : ¬ Conv (result (tree (flip s))) sample.rhs := by
  intro h
  have e := (solution _).mp h
  erw [tree_eq,product,single_two] at e
  have m := congrArg (fun x : A => target.read x 0) e
  change none = some goalCode at m
  cases m

end Matching.Neutral.Branch
