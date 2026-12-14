import SideTrace

namespace Matching.Side

open Visibility
open Matching.Callback (Batch)
open StretchOps (obs)
open Saturation (Form)

def remove (t : Tm Γ a) := if literal t then spare _ _ else patch t

def Charged (t : Tm Γ a) :=
  3 < (initial t).order ∧
    (literal t = true ∨ (unary (initial t) = true ∧ patch t ≠ t))

variable {Γ : Ctx} {a : Ty} {i r n : Nat} {e : Envs Γ} {A : Sig}
  {t : Tm Γ (.atom i)} {X : Batch Γ (.atom i)}

theorem Charged.drop (p : Charged t) (l : Long t) (v : Uses A t) :
    Long (remove t) ∧ Uses A (remove t) ∧ Drops t (remove t) := by
  unfold remove
  split
  · exact ⟨(AtomPath.spare_code (K := A) _ _).2.1,(AtomPath.spare_code _ _).2.2,
      lower l (by
        intro m
        subst t
        have h : 3 < 1 := p.1
        omega)⟩
  · next q =>
    obtain ⟨h,g,c⟩ := smaller (Visit.ends (q := false) l) v
    exact ⟨.base h,g,c.resolve_left (p.2.resolve_left q).2⟩

def addAt (n : Nat) (X : Batch Γ a) (t : Tm Γ a) : Batch Γ a :=
  fun k => if k = some n then t else X k

theorem obs_add (n : Nat) (X : Batch Γ a) (t : Tm Γ a) (e : Envs Γ) :
    obs e (addAt n X t) = CompleteHead.altered (obs e X) n (eval rigid (e (some n)) t) := by
  funext k
  by_cases h : k = some n
  · subst k; simp [addAt,obs,CompleteHead.altered]
  · simp [addAt,obs,CompleteHead.altered,h]

end Matching.Side
