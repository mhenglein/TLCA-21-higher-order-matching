import FixedAmplify

/-! A pair of pure closed terms. A successful input to the original
matching equation gives a context returning n and 2n. Without a
successful input no pure context can distinguish them at n. -/
namespace Matching.Fixed.Observation

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open Adversary.Powers (power Counts dark up observe recognize eval_numeral)

def query (n : Nat) (b : Bool) (q : Tm [S] C) : Tm [] (S ⇒ C) :=
  .lam (.app (sub empty (amplify n b)) q)

def provide (x : Tm [] S) : Tm [] ((S ⇒ C) ⇒ C) := .lam (.app (.var .vz) (sub empty x))

theorem query_run (n : Nat) (b : Bool) (q : Tm [S] C) (x : Tm [] S) :
    value (.app (query n b q) x) = value (.app (amplify n b) (sub (push x empty) q)) := by
  rw [query,value_lam,sub,weaken_close]

theorem provide_run (n : Nat) (b : Bool) (q : Tm [S] C) (x : Tm [] S) :
    count (.app (provide x) (query n b q)) =
      power (testFn (sub (push x empty) q) b Nat.succ) n (0 : Nat) := by
  unfold count provide
  rw [value_lam,sub,weaken_close,sub]
  exact (congrFun (congrFun (query_run n b q x) Nat.succ) (0 : Nat)).trans
    (amp_eval _ n b Nat.succ _)

theorem query_count (n : Nat) (b : Bool) (q : Tm [S] C) (x : Tm [] S)
    (f : Nat → Nat) (z : Nat) :
    (value (.app (query n b q) x) f z : Nat) = power (testFn (sub (push x empty) q) b f) n z :=
  (congrFun (congrFun (query_run n b q x) f) z).trans (amp_eval _ n b f z)

theorem equal_query (n : Nat) (p : 0 < n) (q : Tm [S] C)
    (h : ∀ x : Tm [] S, ¬ Conv (sub (push x empty) q) one) :
    Rel (cut n) (S ⇒ C) (value (query n false q)) (value (query n true q)) := by
  apply pointwise
  intro x
  apply pointwise
  intro f
  apply pointwise
  intro z
  change (cut n).r (value (.app (query n false q) x) (value f) (value z))
    (value (.app (query n true q) x) (value f) (value z))
  rw [query_count n false q x (value f) (value z),query_count n true q x (value f) (value z)]
  rcases unary_shape f with ⟨d,e⟩|⟨d,e⟩
  · erw [e]
    exact test_translation (h x) _ _ _ p
  · erw [e]
    exact Or.inl rfl

theorem norm_step (q : Tm [] C) (h : Conv q one) (b : Bool) :
    testFn q b Nat.succ = fun x => (if b then 2 else 1) + x := by
  have t : value q = value one := h.semantic _ _
  funext x
  unfold testFn
  rw [t]
  cases b
  · exact Nat.add_comm x 1
  · exact Nat.add_comm x 2

theorem provide_counts (n : Nat) (q : Tm [S] C) (x : Tm [] S)
    (h : Conv (sub (push x empty) q) one) :
    count (.app (provide x) (query n false q)) = n ∧
    count (.app (provide x) (query n true q)) = n*2 := by
  simp only [provide_run,norm_step _ h,power_add]
  simp

theorem numeral_pure (n : Nat) : Uses [] (numeral n (Γ := Γ)) := by
  refine ⟨unary_ok,atom_ok,?_⟩
  induction n with
  | zero => exact atom_ok
  | succ n ih => exact ⟨unary_ok,ih⟩

theorem transform_pure (b : Bool) : Uses [] (transform b (Γ := Γ)) := by
  refine ⟨church_ok,unary_ok,atom_ok,⟨church_ok,skip_ok _⟩,⟨church_ok,?_⟩,atom_ok⟩
  cases b
  · exact unary_ok
  · exact ⟨atom_ok,unary_ok,unary_ok,atom_ok⟩

theorem amplify_pure (n : Nat) (b : Bool) : Uses [] (amplify n b) :=
  ⟨church_ok,⟨⟨church_ok,church_ok,unary_ok,church_ok,church_ok,unary_ok⟩,
    numeral_pure _⟩,transform_pure _,church_ok⟩

theorem query_pure {q : Tm [S] C} (s : One S) (h : Uses [] q) (n : Nat) (b : Bool) :
    Uses [] (query n b q) := ⟨s,uses_weaken (amplify_pure _ _),h⟩

theorem provide_pure {x : Tm [] S} (s : One S) (h : Uses [] x) :
    Uses [] (provide x) := ⟨⟨s,church_ok⟩,⟨s,church_ok⟩,uses_weaken h⟩

end Matching.Fixed.Observation
