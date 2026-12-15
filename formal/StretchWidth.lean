import Histogram
import Whole

/-! At a root, and after a rigid head or a change of result atom, skip
    the leading block. On a descent into the argument of an ordinary
    head with the same result atom, start counting new free functions.
    Keep the same threshold until the next reset. -/
namespace Matching.StretchWidth
open Visibility Live

abbrev Mark := Option Nat

def fresh : Mark → Nat → Bool
  | none, _ => false
  | some m, j => decide (m ≤ j)

def before (m : Mark) := fun i => !(fresh m i)

variable {Γ : Ctx} {a b : Ty} {k : Nat} {m : Mark}

def old (m : Mark) (t : Tm Γ a) := ((active t).filter (before m)).length
def recent (m : Mark) (t : Tm Γ a) := ((active t).filter (fresh m)).length

def enter (r : Roles Γ) (m : Mark) (f : Tm Γ (a ⇒ b)) : Mark :=
  if fixed r f = true ∨ a.result ≠ b.result then none else some (m.getD Γ.length)

def Local (k : Nat) : {Γ : Ctx} → {a : Ty} → Roles Γ → Bool → Mark → Tm Γ a → Prop
  | _,_,_,_,m,t@(.var _) => recent m t ≤ k
  | _,_,_,_,_,.con _ => True
  | _,_,r,q,m,t@(.lam u) => recent m t ≤ k ∧ Local k (more r q) q m u
  | _,_,r,_,m,t@(.app f u) => recent m t ≤ k ∧ Local k r false m f ∧
      Local k r (fixed r f) (enter r m f) u

def Fits (k : Nat) (σ : Sub Γ []) :=
  ∀ {a} (x : Var Γ a), Long (σ x) ∧ Local k closedRoles false none (σ x)

def Within (P : Problem) (k : Nat) := ∃ σ, Solves P σ ∧ Fits k σ

theorem parts (m : Mark) (t : Tm Γ a) : width t = old m t + recent m t := by
  unfold width old recent
  induction active t with
  | nil => rfl
  | cons i l ih =>
    cases e : fresh m i <;> simp only [List.filter_cons,before,e,Bool.not_true,
      Bool.not_false,ite_true,Bool.false_eq_true,ite_false,List.length_cons] <;> omega

theorem filtered (g : Nat → Bool) {t : Tm Γ a} {u : Tm Γ b} (h : refs u ⊆ refs t) :
    ((active u).filter g).length ≤ ((active t).filter g).length :=
  List.Nodup.length_le_of_subset (List.Pairwise.filter g (unique u))
    (List.filter_subset g (fun _ p => mem.mpr (h (mem.mp p))))

theorem root_bound {r : Roles Γ} {q : Bool} {t : Tm Γ a} (h : Local k r q m t) :
    width t ≤ old m t + k := by
  rw [parts m]
  apply Nat.add_le_add_left
  cases t with
  | var => exact h
  | @con Γ a i =>
    have u : active (.con i : Tm Γ a) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j p
      have z := mem.mp p
      simp [refs] at z
    rw [recent,u]
    exact Nat.zero_le _
  | app | lam => exact h.1

theorem of_narrow (t : Tm Γ a) (r : Roles Γ) (q : Bool) (m : Mark)
    (p : narrow k t = true) : Local k r q m t := by
  have each {Δ : Ctx} {b : Ty} (u : Tm Δ b) (e : narrow k u = true) (s : Mark) :
      recent s u ≤ k := Nat.le_trans (List.length_filter_le _ _) (root e)
  induction t generalizing q m with
  | var => exact each _ p m
  | con => trivial
  | lam t ih => exact ⟨each _ p m,ih _ _ _ ((Bool.and_eq_true _ _).mp p).2⟩
  | app f t l h =>
    obtain ⟨s,u⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp p).2
    exact ⟨each _ p m,l r false m s,h _ _ _ u⟩

theorem necessary {P : Problem} (s : ExistsWidth P k) : Within P k := by
  obtain ⟨σ,v,w⟩ := s
  exact ⟨σ,v,fun i => ⟨(w i).1,of_narrow _ _ _ _ (w i).2⟩⟩

end Matching.StretchWidth
