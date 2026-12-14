import FixedReplacement

/-! One finite procedure covers every easy target list. There is
a single unknown, shared by all rows. Its type is part of the input. -/
namespace Matching.Fixed.Forest

open Scan (O D P One)
open Adversary.Trim (C one)
open HOM.PCP (Input Solution)
variable {Γ Δ : Ctx} {S T : Ty}

abbrev Row (s : Ty) := Tm [s] O × Goal

structure Suite where
  arg : Ty
  rows : List (Row arg)

def targets (u : Suite) := u.rows.map Prod.snd

def Fits (u : Suite) (σ : Sub [u.arg] []) :=
  ∀ r ∈ u.rows, Conv (sub σ r.1) (ground r.2)

def SolvesAll (u : Suite) := ∃ σ, Fits u σ

def Within (K : Sig) (u : Suite) := One u.arg ∧
  ∀ r ∈ u.rows, Uses K r.1 ∧ Uses K (ground r.2)

def candidates : List Goal → List Goal
  | [t] => subs t
  | _ => [.a]

def solve (u : Suite) : Bool :=
  (candidates (targets u)).any fun v =>
    u.rows.all fun r => check (sub (attempt u.arg v) r.1) (ground r.2)

theorem solve_iff (u : Suite) :
    solve u = true ↔ ∃ v ∈ candidates (targets u), Fits u (attempt u.arg v) := by
  simp only [solve,List.any_eq_true,List.all_eq_true,check_iff,Fits]

theorem solves_some (u : Suite) (h : solve u = true) : SolvesAll u := by
  obtain ⟨_,_,k⟩ := (solve_iff u).mp h
  exact ⟨_,k⟩

theorem solve_easy (u : Suite) (k : Within alphabet u) (e : Easy (targets u)) :
    solve u = true ↔ SolvesAll u := by
  refine ⟨solves_some u,?_⟩
  rintro ⟨σ,h⟩
  apply (solve_iff u).mpr
  rcases u with ⟨s,_|⟨r,_|⟨z,rs⟩⟩⟩
  · exact ⟨.a,.head _,fun _ i => nomatch i⟩
  · obtain ⟨b,i,v⟩ := replace r.1 (k.2 r (.head _)).1 σ r.2 e (h r (.head _))
    refine ⟨b,i,?_⟩
    intro t ht
    have eq : t = r := List.mem_singleton.mp ht
    exact eq.symm ▸ v
  · refine ⟨.a,.head _,?_⟩
    intro t ht
    have eq : t.2 = .a := e t.2 (List.mem_map_of_mem ht)
    have old := h t ht
    rw [eq] at old ⊢
    exact replace_leaf t.1 (k.2 t ht).1 σ old

theorem unary_small (n : Nat) : Small (Nat.repeat Goal.c n .a) := by
  induction n with
  | zero => exact trivial
  | succ n ih => exact ih

theorem fork_small : Small (.p .a .a) := ⟨rfl,rfl⟩

end Matching.Fixed.Forest
