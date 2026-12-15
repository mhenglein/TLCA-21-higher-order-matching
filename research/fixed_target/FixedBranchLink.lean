import FixedBranchForward

/-! # Interpreting the extra tests in matching syntax

A rigid symbol in a proposed solution can have any type. Interpret
it in the scan model and recover a single old-language term used
in every equation. For positive witnesses use the three colors
that distinguish the identity child. -/
namespace Matching.Fixed.Functional.Branch
open Adversary.Powers (Counts dark nil)
open Adversary.Trim (C one)
open Scan (N GT GV GTm O D One mono)
open GroundConversion (ev emptyEnv)
open HOM.Unary
open HOM.TwoValued (check check_app)
open HOM.PCP (Input Solution)
open Child (Row P J goal green pin read)
variable {Γ : Ctx} {S : Ty} {K : Nat → Type} {g : List GT} {t : GT} {L : Type}

abbrev T (ls : List L) := New (X ls)

theorem closed_value (W : Constants K) (e : Assignment K Γ) (v : Tm [] S)
    (z : Assignment K []) : eval W e (sub empty v) = eval W z v := by
  rw [eval_sub]
  have k : (fun {a} (i : Var [] a) => eval W e (empty i)) = @z := by
    funext _ i
    cases i
  rw [k]

/-- When the only uses of c are in the literal c a, its action
outside zero does not matter. -/
theorem literal (R : K 0 → Nat → Prop) (W : Constants K)
    (v : GTm g t) (p : HOM.TwoValued.check v = true)
    (x : Var Γ O) (f : Var Γ D) (ρ : Vars g Γ)
    (z : Assignment K Γ) (e : GroundConversion.Env g)
    (hx : R (z x) 0) (hf : R (z f (z x)) 1)
    (h : ∀ {a} (i : GV g a), Link R a (z (ρ i)) (e i)) :
    Link R t (eval W z (abstractAt v x f ρ)) (ev v e) := by
  induction v generalizing Γ with
  | var i => exact h i
  | a => exact hx
  | c => contradiction
  | app v u l r =>
    obtain b|b := Bool.or_eq_true_iff.mp p
    · obtain ⟨k,d⟩ := Bool.and_eq_true_iff.mp b
      exact l k x f ρ z e hx hf h _ _ (r d x f ρ z e hx hf h)
    · cases v <;> cases u <;> first | contradiction | exact hf
  | lam v ih =>
    intro a b t
    apply ih p (.vs x) (.vs f) (lift ρ) (extend a z) (GroundConversion.ext b e) hx hf
    intro _ i
    cases i with
    | z => exact t
    | s j => exact h j

theorem closed_literal (R : K 0 → Nat → Prop) (W : Constants K) (z : Assignment K [])
    (v : GTm [] t) (p : HOM.TwoValued.check v = true) (b : K 0) (f : K 0 → K 0) (hx : R b 0) (hf : R (f b) 1) :
    Link R t (eval W z (witness v) f b) (ev v emptyEnv) :=
  literal R W v p .vz (.vs .vz) (fun i => nomatch i)
    (extend (a := O) b (extend (a := D) f z)) emptyEnv hx hf (fun i => nomatch i)

def paint (v : Option Nat) : Nat → Prop
  | 0 => v = none
  | n + 1 => v = some n

theorem paint_read : Link (K := Counts) paint H read accept := by
  intro f g h
  have b : paint (f pin) (g 2) := h pin 2 rfl
  have i : f pin = pin ↔ g 2 = 2 := by
    cases h' : g 2 with
    | zero => rw [h'] at b; rw [show f pin = none from b]; simp [pin]
    | succ n =>
      rw [h'] at b
      rw [show f pin = some n from b]
      simp [pin]
      exact ⟨Option.some.inj,congrArg some⟩
  unfold Child.read accept
  split <;> split
  · rfl
  · exact False.elim (by apply_assumption; exact i.mp (by assumption))
  · exact False.elim (by apply_assumption; exact i.mpr (by assumption))
  · rfl

def markerFn : Tm (Child.H :: Γ) D :=
  .lam (.app (.var (.vs .vz)) (.lam (.var .vz)))

def dispatch (ls : List L) : Tm [] (New (Pattern ls) ⇒ T ls ⇒ Row) :=
  .lam (.lam (.lam (.lam
    (.app (.app (.app (.app (.var (.vs (.vs (.vs .vz)))) markerFn) (.var (.vs .vz))) (.var .vz))
      (.app (.app (.var (.vs (.vs .vz))) markerFn) (.var (.vs .vz)))))))

def add (ls : List L) (s : GTm [] (Pattern ls)) : Tm [T ls] Row :=
  .app (.app (sub empty (dispatch ls)) (sub empty (witness s))) (.var .vz)

def codeOne : Tm [] D := .lam (.app (.con 1 : Tm [O] D) (.con 0))

def recoverX (ls : List L) (w : Tm [] (T ls)) : GTm [] (X ls) :=
  Scan.recover (.app (.app w codeOne) (.con 0))

theorem readX (ls : List L) (w : Tm [] (T ls)) :
    Link (K := N) Eq (X ls) (eval Scan.constants Scan.Empty w (fun _ => (1 : Nat)) (0 : Nat))
      (ev (recoverX ls w) emptyEnv) :=
  (same_iff ..).mpr (Scan.recovery (.app (.app w codeOne) (.con 0)))

theorem extra_back (ls : List L) (w : Tm [] (T ls)) (s : GTm [] (Pattern ls))
    (e : s ∈ extras ls) (h : Conv (sub (push w empty) (add ls s)) goal) :
    ev s emptyEnv charge (ev (recoverX ls w) emptyEnv) = 1 := by
  have y := closed_literal (K := N) Eq Scan.constants Scan.Empty s (check_extras ls s e)
    (0 : Nat) (fun _ => (1 : Nat)) rfl rfl
  have u : Link (K := N) Eq H charge charge := fun _ _ k => congrArg Nat.succ (k (0 : Nat) 0 rfl)
  have m := y _ _ u _ _ (readX ls w)
  rw [add,sub,sub,sub,weaken_close,weaken_close,push] at h
  exact Eq.trans (Eq.symm m) (congrFun (congrFun (h.semantic Scan.constants Scan.Empty) (0 : Nat)) charge)

theorem extra_front (ls : List L) (v : GTm [] (X ls)) (c : HOM.TwoValued.check v = true)
    (s : GTm [] (Pattern ls)) (e : s ∈ extras ls)
    (h : ev s emptyEnv accept (ev v emptyEnv) = 1) :
    Conv (sub (push (witness v) empty) (add ls s)) goal := by
  rw [add,sub,sub,sub,weaken_close,weaken_close,push,← Child.row_test]
  have y := closed_literal paint dark nil s (check_extras ls s e) none (fun _ => green) rfl rfl
  have w := closed_literal paint dark nil v c none (fun _ => green) rfl rfl
  have k : paint _ (ev s emptyEnv accept (ev v emptyEnv)) := y _ _ paint_read _ _ w
  rw [h] at k
  exact k

end Matching.Fixed.Functional.Branch
