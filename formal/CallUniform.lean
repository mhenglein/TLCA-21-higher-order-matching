import CallInduction

/-! All contexts over a finite palette have only finitely many
different grids at a fixed number of rows, even with repeated types.
The uniform cutoff below is existential, not an effective modulus. -/
namespace Matching.CallSource

open Rows

variable {F : Frame} {K : Sig} {Γ Δ : Ctx} {a : Ty} {n k : Nat}
  {hk : n ≤ k} {e : Env F n Γ} {u : Env F n Δ} {U : List Ty}

abbrev Entry (F : Frame) (n : Nat) := (t : Ty) × (Fin n → F.Value t)

def entries (F : Frame) (U : List Ty) (n : Nat) : List (Entry F n) :=
  U.flatMap fun t => ((Table.ofList (List.finRange n) List.mem_finRange).fn
    (F.table t) (F.interp t 0)).rows.map fun x => ⟨t,x⟩

theorem entries_mem (h : a ∈ U) (v : Fin n → F.Value a) :
    (⟨a,v⟩ : Entry F n) ∈ entries F U n :=
  List.mem_flatMap.mpr ⟨a,h,List.mem_map.mpr ⟨v,Table.covers _ _,rfl⟩⟩

def occurs (e : Env F n Γ) (y : Entry F n) :=
  ∃ x : Var Γ y.1, y.2 = fun i => e i x

noncomputable def mask (U : List Ty) (e : Env F n Γ) :
    Fin (entries F U n).length → Bool := by
  classical
  exact fun i => decide (occurs e ((entries F U n).get i))

theorem mask_map (l : Γ ⊆ U) (z : mask U e = mask U u) (hk : n ≤ k) :
    Maps (grid F hk e) (grid F hk u) id := by
  classical
  intro t v g
  obtain ⟨x,r⟩ := g
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp (entries_mem (l x.mem) (n := n) (F := F) v)
  have of_e : occurs e (⟨t,v⟩ : Entry F n) := ⟨x,r⟩
  have of_u : occurs u (⟨t,v⟩ : Entry F n) := by
    have b := congrFun z i
    unfold mask at b
    rw [eq] at b
    exact of_decide_eq_true (b.symm.trans (decide_eq_true of_e))
  exact of_u

def UniformAt (F : Frame) (K : Sig) (U : List Ty) (n k : Nat) :=
  ∀ {Γ : Ctx} (e : Env F n Γ), Γ ⊆ U → ∀ hk : n ≤ k, ∀ t ∈ U, ∀ v,
    Admits F K e t v (atBudget hk) → Admits F K e t v none

theorem fixed_rows (F : Frame) (K : Sig) (U : List Ty) (n : Nat) :
    ∃ l, ∀ k, l ≤ k → UniformAt F K U n k := by
  let N := (entries F U n).length
  let T := (Table.ofList (List.finRange N) List.mem_finRange).fn
    (Table.ofList [true,false] (by intro b; cases b <;> simp)) false
  let R := fun (z : Fin N → Bool) (k : Nat) =>
    ∀ {Γ : Ctx} (e : Env F n Γ), Γ ⊆ U → mask U e = z → ∀ hk : n ≤ k, ∀ t ∈ U, ∀ v,
      Admits F K e t v (atBudget hk) → Admits F K e t v none
  have one (z : Fin N → Bool) : ∃ l, ∀ k, l ≤ k → R z k := by
    by_cases p : ∃ Γ : Ctx, ∃ u : Env F n Γ, Γ ⊆ U ∧ mask U u = z
    · obtain ⟨Δ,u,m,rfl⟩ := p
      obtain ⟨l,w⟩ := settled_over F K u U
      refine ⟨l,?_⟩
      intro k le Γ e l eq hk t y v g j hj
      have a : Admits F K u t v none := w k le hk t y v
        (reindex (z := grid F hk u) g id (mask_map l eq hk))
      exact reindex (z := grid F hj e) (a j hj) id (mask_map m eq.symm hj)
    · exact ⟨0,fun _ _ {_} e m eq => False.elim (p ⟨_,e,m,eq⟩)⟩
  obtain ⟨l,w⟩ := finite_cut T.rows R (fun z _ => one z)
  exact ⟨l,fun k le {_} e m => w k le _ (T.covers (mask U e)) e m rfl⟩

theorem uniform (F : Frame) (K : Sig) (U : List Ty) (M : Nat) :
    ∃ k, M ≤ k ∧ ∀ n ≤ M, UniformAt F K U n k := by
  obtain ⟨l,w⟩ := finite_cut (List.range (M+1)) (UniformAt F K U)
    (fun n _ => fixed_rows F K U n)
  exact ⟨max M l,Nat.le_max_left _ _,fun n m =>
    w _ (Nat.le_max_right _ _) n (List.mem_range.mpr (Nat.succ_le_succ m))⟩

end Matching.CallSource
