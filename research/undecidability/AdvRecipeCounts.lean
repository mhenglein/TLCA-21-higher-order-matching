import AdvRecipeLevels

/-! A level records exactly a capped positive numeral. The relation
is stable under evaluation of every recipe. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

def mult (p q : Model C) : Model C := fun f => p (q f)

theorem count_mult (i j : Nat) : mult (count i) (count j) = count (i*j) := by
  funext f x
  induction i with
  | zero => rw [Nat.zero_mul]; rfl
  | succ i h =>
    change Powers.power f j (mult (count i) (count j) f x) = _
    rw [h,Nat.succ_mul,Nat.add_comm (i*j)]
    exact power_sum f _ _ _

def Means (x : Level) (v : Model C) := ∃ i : Pos, v = count i.val ∧ grade i = x

def Acts (f : Wire) (v : Model A) := ∀ i : Pos, Means (f (grade i)) (v (count i.val))

def Reads (s : Port (Fin d)) (v : Model (Box d)) :=
  ∀ x : Fin d → Pos, Means (s (grades x)) (offer v (counts x))

theorem Means.id (i : Pos) : Means (grade i) (count i.val) := ⟨i,rfl,rfl⟩
theorem Means.unit : Means one (count 1) := Means.id (number one)
theorem Means.double : Means two (count 2) := Means.id (number two)

theorem Means.mul {x y v w} (h : Means x v) (k : Means y w) :
    Means (x.mul y) (mult v w) := by
  obtain ⟨i,rfl,rfl⟩ := h
  obtain ⟨j,rfl,rfl⟩ := k
  let m : Pos := ⟨i.val*j.val,Nat.mul_pos i.property j.property⟩
  refine ⟨m,count_mult i.val j.val,Level.inj ?_⟩
  rw [grade_num,Level.mul_num]
  exact min_mul ((grade_num i).symm.trans (Nat.min_eq_left (grade i).bound).symm)
    ((grade_num j).symm.trans (Nat.min_eq_left (grade j).bound).symm)

theorem Means.small {x v} (h : Means x v) (k : x.num < 3) : v = count x.num := by
  obtain ⟨i,rfl,rfl⟩ := h
  have a := grade_num i
  exact congrArg count (show i.val = _ by omega)

theorem Acts.map {f v} (h : Acts f v) {x y} (k : Means x y) : Means (f x) (v y) := by
  obtain ⟨i,rfl,rfl⟩ := k
  exact h _

theorem Reads.map {s : Port (Fin d)} {v} (h : Reads s v) {x y}
    (k : ∀ i, Means (x i) (y i)) : Means (s x) (offer v y) := by
  let w := fun i => Classical.choose (k i)
  have a : y = counts w := funext fun i => (Classical.choose_spec (k i)).1
  have b : grades w = x := funext fun i => (Classical.choose_spec (k i)).2
  rw [a,← b]
  exact h _

def arithmetic (s t : Model (Box d)) (u : Fin d × Fin d → Model A) :
    Algebra (Fin d) (Model C) :=
  ⟨count 1,count 2,mult,offer s,offer t,u⟩

theorem means_use {s t : Port (Fin d)} {w : Children (Fin d)}
    {u v : Model (Box d)} {y : Fin d × Fin d → Model A}
    (a : Reads s u) (b : Reads t v) (c : ∀ i, Acts (w i) (y i)) (x : Pos) (p : Recipe (Fin d)) :
    Means (use (levels s t w) (grade x) p) (use (arithmetic u v y) (count x.val) p) := by
  have h : Related Means (levels s t w) (arithmetic u v y) :=
    ⟨Means.unit,Means.double,Means.mul,a.map,b.map,fun i => (c i).map⟩
  exact h.use (Means.id x) p

end Matching.Adversary.Arena.Code
