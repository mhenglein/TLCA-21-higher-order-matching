import Meet

/-! A family with unboundedly many sensitive coordinates but closure
under mixing any two successes. The observation set uses one slot.
For a rigid application to a leaf, success after two uses of an
inside unary function implies success after just one. -/
namespace Matching.Meet

open Rows CallCode Star

variable {F : Frame} {K : Sig} {d i n k : Nat} {h : 2 ≤ d}
  {D : Closed} {f g p : F.Value (U i)} {x y z : F.Base i}

def OneSlot (D : Closed) :=
  ∀ i j k v w, D.test i j v → D.test i k w → j = k

def Short (D : Closed) (F : Frame) (K : Sig) (h : 2 ≤ d) (i : Nat) :=
  ∀ {f : F.Value (U i)} {x : F.Base i}, Inside F K h (U i) f →
    Inside F K h (.atom i) x → ∀ n c, D.test i n c →
      F.read (f (f x)) n = some c → F.read (f x) n = some c

def small (n : Nat) (a : Ty) (l r : Nat) : Closed where
  test _ j c := j = n ∧ (c = .app a (.con l) (.con r) ∨ ∃ t, c = .con t)
  body := by rintro _ _ _ ⟨_,e|⟨_,e⟩⟩ <;> cases e
  parts := by
    rintro _ _ _ _ _ ⟨q,e|⟨_,e⟩⟩ <;> cases e
    exact ⟨⟨q,.inr ⟨_,rfl⟩⟩,⟨q,.inr ⟨_,rfl⟩⟩⟩

theorem single_slot (n : Nat) (a : Ty) (l r : Nat) : OneSlot (small n a l r) :=
  fun _ _ _ _ _ e q => e.1.trans q.1.symm

theorem short (n : Nat) (a : Ty) (l r : Nat) :
    Short (small n a l r) F K h i := by
  intro f x m p j c t e
  rcases t with ⟨rfl,rfl|⟨w,rfl⟩⟩
  · apply Classical.byContradiction
    intro miss
    let S := small j a l r
    have w := inside_app m p
    have u : CallCode.Rel S F K h (.atom i) (f x) x := by
      refine ⟨w,p,?_⟩
      rintro b z ⟨eq,q|⟨v,q⟩⟩ hit <;> subst b <;> subst z
      · exact (miss hit).elim
      · have both := (twice_bit m p j v).mp hit
        rw [e] at both
        cases both
    have k := ((CallCode.self S m).2.2 _ _ u).2.2
    exact miss (k j _ ⟨rfl,.inl rfl⟩ e)
  · exact (twice_bit m p j w).mpr e

def iter (F : Frame) (i : Nat) (f : F.Value (U i)) : Nat → F.Base i → F.Base i
  | 0, x => x
  | k+1, x => f (iter F i f k x)

def numeral (i : Nat) (k : Nat) : Tm [] (N i) :=
  .lam (.lam (Nat.rec (motive := fun _ => Tm [.atom i,U i] (.atom i))
    (.var .vz) (fun _ t => .app (.var (.vs .vz)) t) k))

theorem num_eval (k : Nat) :
    F.denote (numeral i k) f x = iter F i f k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem num_in (F : Frame) (K : Sig) (h : 2 ≤ d) (i k : Nat) :
    Inside F K h (N i) (F.denote (numeral i k)) := by
  apply Ceiling.denoted
  induction k with
  | zero => trivial
  | succ _ ih => exact And.intro trivial ih

theorem iter_in (f0 : Inside F K h (U i) f) (x0 : Inside F K h (.atom i) x)
    (k : Nat) : Inside F K h (.atom i) (iter F i f k x) := by
  induction k with
  | zero => exact x0
  | succ _ ih => exact inside_app f0 ih

theorem fewer (S : Short D F K h i) (f0 : Inside F K h (U i) f)
    (x0 : Inside F K h (.atom i) x) {t : Code} (q : D.test i n t)
    (m : F.read (iter F i f (k+1) x) n = some t) : F.read (f x) n = some t := by
  induction k with
  | zero => exact m
  | succ k ih => exact ih (S f0 (iter_in f0 x0 k) _ _ q m)

theorem powers (os : OneSlot D) (S : Short D F K h i)
    (r : Rel D F K h (U i) f g p) (v : Rel D F K h (.atom i) x y z)
    (k l : Nat) :
    Rel D F K h (.atom i) (iter F i f (k+1) x)
      (iter F i g (l+1) y) (iter F i p (k+1) z) := by
  obtain ⟨f0,g0,p0⟩ := entries r
  obtain ⟨x0,y0,z0⟩ := entries v
  refine ⟨⟨iter_in f0 x0 _,iter_in g0 y0 _,iter_in p0 z0 _⟩,?_⟩
  intro n c q a
  induction k with
  | zero =>
    intro b
    exact (r.2 _ _ _ v).2 _ _ q (fewer S g0 y0 q a) b
  | succ k ih =>
    intro b
    have mid := S p0 (iter_in p0 z0 k) n c q b
    have left := ih mid
    have m : Rel D F K h (.atom i) (iter F i f (k+1) x)
        (iter F i g l y) (iter F i p (k+1) z) := by
      refine ⟨⟨iter_in f0 x0 _,iter_in g0 y0 _,iter_in p0 z0 _⟩,?_⟩
      intro j t w _ hit
      have eq := os _ _ _ _ _ q w
      subst j
      exact left.trans (mid.symm.trans hit)
    exact (r.2 _ _ _ m).2 _ _ q a b

theorem numbers (os : OneSlot D) (S : Short D F K h i) (k l : Nat) :
    Rel D F K h (N i) (F.denote (numeral i (k+1)))
      (F.denote (numeral i (l+1))) (F.denote (numeral i (k+1))) := by
  have a := num_in F K h i (k+1)
  have b := num_in F K h i (l+1)
  refine ⟨⟨a,b,a⟩,?_⟩
  intro f g p r
  obtain ⟨f0,g0,p0⟩ := entries r
  refine ⟨⟨inside_app a f0,inside_app b g0,inside_app a p0⟩,?_⟩
  intro x y z v
  erw [num_eval,num_eval,num_eval]
  exact powers os S r v k l

theorem small_numbers (F : Frame) (K : Sig) (h : 2 ≤ d) (n : Nat) (a : Ty)
    (u v i k l : Nat) :
    Rel (small n a u v) F K h (N i) (F.denote (numeral i (k+1)))
      (F.denote (numeral i (l+1))) (F.denote (numeral i (k+1))) :=
  numbers (single_slot n a u v) (short n a u v) k l

end Matching.Meet
