import Two
import Whole

/-! Every surrounding function can matter on the *same* forced subterm.
    Read one bit per binder. Level zero chooses the binary constructor.
    Each later level chooses one of two unary constructors. -/
namespace Matching.Recall

open Examples Counting Live Ground

abbrev Bits := Nat → Bool
def bin (b : Bits) := if b 0 then 2 else 1
def tag (b : Bits) (i : Nat) := if b i then 4 else 3

def input (b : Bits) : (j : Nat) → Assignment Tree (stack j)
  | 0 => extend (sample (bin b)) reflectVars
  | j+1 => extend (rigid D (tag b (j+1))) (input b j)

def word (b : Bits) : Nat → Code
  | 0 => binary (bin b) (.con 0) (.con 0)
  | j+1 => unary (tag b (j+1)) (word b j)

theorem read_bits (b c : Bits) (j : Nat) (e : word b j = word c j) :
    ∀ i ≤ j, b i = c i := by
  induction j with
  | zero =>
    intro i p
    rw [Nat.eq_zero_of_le_zero p]
    have t : bin b = bin c :=
      Code.con.inj (Code.app.inj (Code.app.inj e).2.1).2.1
    unfold bin at t
    split at t <;> split at t <;> simp_all
  | succ j ih =>
    intro i p
    by_cases h : i = j+1
    · subst i
      have t : tag b (j+1) = tag c (j+1) :=
        Code.con.inj (Code.app.inj e).2.1
      unfold tag at t
      split at t <;> split at t <;> simp_all
    · exact ih (Code.app.inj e).2.2 i (by omega)

theorem length (j : Nat) : (stack j).length = j+1 := by
  induction j with
  | zero => rfl
  | succ j h => exact congrArg Nat.succ h

theorem earlier (b c : Bits) (j : Nat) (i : Nat)
    (h : ∀ k, k ≠ i → b k = c k) {a : Ty} (x : Var (stack j) a)
    (q : x.level ≠ i ∨ charge a = 0) : input b j x = input c j x := by
  induction j generalizing a with
  | zero =>
    cases x with
    | vs x => cases x
    | vz =>
      have w : (0 : Nat) ≠ i := q.resolve_right (by decide)
      change sample (bin b) = sample (bin c)
      rw [bin,bin,h 0 w]
  | succ j ih =>
    cases x with
    | vz =>
      have w : (stack j).length ≠ i := q.resolve_right (by decide)
      rw [length] at w
      change rigid D (tag b (j+1)) = rigid D (tag c (j+1))
      rw [tag,tag,h _ w]
    | vs x => exact ih x q

theorem ignore {Γ : Ctx} {a : Ty} (t : Tm Γ a) (e f : Assignment Tree Γ)
    (i : Nat) (p : i < Γ.length)
    (h : ∀ {b} (x : Var Γ b), x.level ≠ i ∨ charge b = 0 → e x = f x)
    (m : i ∉ refs t) : eval rigid e t = eval rigid f t := by
  induction t with
  | @var Γ a x =>
    cases a with
    | atom j => exact h x (Or.inr rfl)
    | arr a b =>
      exact h x (Or.inl (fun eq => m (List.mem_singleton.mpr eq.symm)))
  | con => rfl
  | app u v hu hv =>
    rw [refs,List.mem_append] at m
    rw [eval,eval,hu e f p h (fun q => m (Or.inl q)),hv e f p h (fun q => m (Or.inr q))]
  | lam t ih =>
    rw [eval,eval]
    funext v
    apply ih (extend v e) (extend v f) (Nat.lt_succ_of_lt p)
    · intro a x u
      cases x with
      | vz => rfl
      | vs x => exact h x u
    · exact fun q => m (List.mem_filter.mpr ⟨q,decide_eq_true p⟩)

theorem all_free {j : Nat} (t : Tm (stack j) A)
    (h : ∀ b, read (input b j) t = word b j) : j+1 ≤ width t := by
  have sub : List.range (j+1) ⊆ active t := by
    intro i p
    have k := List.mem_range.mp p
    apply Live.mem.mpr
    by_cases m : i ∈ refs t
    · exact m
    exfalso
    let b : Bits := fun _ => false
    let c : Bits := fun z => decide (z = i)
    have d : ∀ z, z ≠ i → b z = c z := by intro z e; simp [b,c,e]
    have u := ignore t (input b j) (input c j) i (by rw [length]; exact k)
      (earlier b c j i d) m
    have w : word b j = word c j := (h b).symm.trans ((congrFun u 0).trans (h c))
    have fail := read_bits b c j w i (Nat.le_of_lt_succ k)
    simp [b,c] at fail
  exact (List.length_range (n := j+1)) ▸ List.nodup_range.length_le_of_subset sub

end Matching.Recall
