import SortCut
import Interpolation

/-! The simultaneous cut also bounds every smallest canonical interpolant.
    Size counts variable and constant occurrences. -/
namespace Matching.AtomPath

open Visibility Interpolation

variable {Γ Δ : Ctx} {a b : Ty} {P : Problem} {i n : Nat}

theorem head_count (s : Code) (i : Nat) : changes i s < heads s := by
  induction s generalizing i with
  | var | con => exact Nat.zero_lt_succ _
  | lam t ih => exact ih i
  | app a f t ihf iht =>
    have p := ihf i
    have q := iht a.result
    have z : gap i a.result ≤ 1 := by unfold gap; split <;> decide
    rw [changes,heads]
    omega

theorem spare_heads (Γ : Ctx) (a : Ty) : heads (code (spare Γ a)) = 1 := by
  induction a generalizing Γ with
  | atom => rfl
  | arr a b _ h => exact h _

def Improves (i n : Nat) (x y : Code) :=
  heads y ≤ heads x ∧ changes i y ≤ n ∧ (heads x ≤ heads y → changes i x ≤ n)

theorem app_improves {f g t u : Code} (h : Improves i n f g)
    (p : gap i a.result ≤ n) (q : Improves a.result (n-gap i a.result) t u) :
    Improves i n (.app a f t) (.app a g u) := by
  unfold Improves at *
  simp only [heads,changes]
  omega

theorem empty_improves (t : Tm Γ a) :
    Improves a.result 0 (code t) (code (cut t 0)) := by
  unfold Improves
  rw [cut,spare_heads,(spare_code (K := []) _ _).1]
  have p := head_count (code t) a.result
  omega

theorem cut_improves (t : Tm Γ a) (n : Nat) :
    Improves a.result n (code t) (code (cut t n)) := by
  induction t generalizing n with
  | var | con =>
    cases n
    · exact empty_improves _
    · exact ⟨Nat.le_refl _,Nat.zero_le _,fun _ => Nat.zero_le _⟩
  | lam t ih =>
    cases n
    · exact empty_improves _
    · exact ih _
  | @app Γ a b f t hf ht =>
    cases n with
    | zero => exact empty_improves _
    | succ n =>
      exact app_improves (a := a) (hf (n+1)) (by unfold gap; split <;> omega) (ht _)

theorem same_profile (t : Tm Γ a) (ρ : Ren Γ Δ) (i : Nat) :
    heads (code (ren ρ t)) = heads (code t) ∧
    changes i (code (ren ρ t)) = changes i (code t) := by
  induction t generalizing Δ i with
  | var | con => exact ⟨rfl,rfl⟩
  | lam t ih => exact ih _ i
  | @app Γ a b f t hf ht =>
    obtain ⟨l,r⟩ := hf ρ i
    obtain ⟨m,s⟩ := ht ρ a.result
    simp only [ren,code,heads,changes,l,r,m,s,and_self]

theorem feed_improves (σ τ : Sub Γ Δ) (x : Var Δ (domains Γ a)) (p : 0 < n)
    (h : ∀ {b} (z : Var Γ b), Improves b.result (n-gap a.result b.result)
      (code (σ z)) (code (τ z))) :
    Improves a.result n (code (feed σ (.var x))) (code (feed τ (.var x))) := by
  induction Γ generalizing a with
  | nil => exact ⟨Nat.le_refl _,Nat.zero_le _,fun _ => Nat.zero_le _⟩
  | cons b Γ ih =>
    have tail := ih (a := b ⇒ a) (fun z => σ (.vs z)) (fun z => τ (.vs z)) x
      (fun z => h (.vs z))
    exact app_improves (a := b) tail (by unfold gap; split <;> omega) (h .vz)

theorem pack_improves (P : Problem) (σ : Candidate P) :
    Improves P.result.result (fuel P) (code (pack P.result σ))
      (code (pack P.result (chosen P σ))) := by
  unfold pack
  rw [code,code]
  apply feed_improves (p := Nat.zero_lt_succ _)
  intro a z
  unfold Improves
  simp only [(same_profile _ _ 0).1,(same_profile _ _ _).2]
  exact cut_improves (σ z) (fuel P - gap P.result.result a.result)

theorem alphabet (t : Tm Γ a) (K : Sig) (h : symbols t ⊆ K) : Uses K t := by
  induction t with
  | var => trivial
  | con => exact Or.inl (h List.mem_cons_self)
  | lam t ih => exact ih h
  | app f t hf ht =>
    exact ⟨hf (fun _ m => h (List.mem_append_left _ m)),
      ht (fun _ m => h (List.mem_append_right _ m))⟩

abbrev Answer (P : Problem) := Tm [] (domains P.unknowns P.result ⇒ P.result)

def Fits (P : Problem) (t : Answer P) :=
  Canonical P.unknowns P.result t ∧ Interpolates P t

theorem improve {t : Answer P} (h : Fits P t) :
    ∃ u, Fits P u ∧ Improves P.result.result (fuel P) (code t) (code u) := by
  obtain ⟨⟨σ,rfl,l⟩,s⟩ := h
  have q := cut_solution (P := P) (σ := σ) ((unpack P.lhs σ).symm.trans s)
  refine ⟨_,⟨⟨chosen P σ,rfl,?_⟩,(unpack P.lhs _).trans q⟩,pack_improves P σ⟩
  intro a i
  exact ((shape (σ i) _ (alphabet _ _ (fun _ m => m))).1 (l i)).1

theorem smallest {t : Answer P} (h : Fits P t)
    (minimal : ∀ u, Fits P u → heads (code t) ≤ heads (code u)) :
    changes P.result.result (code t) ≤ fuel P := by
  obtain ⟨u,q,_,_,z⟩ := improve h
  exact z (minimal u q)

end Matching.AtomPath
