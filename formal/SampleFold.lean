import SampleMaps

/-! Reuse the position of one old variable when two columns agree.
Compute a sufficient number of positions from a sample size, independent
of the size of the current term. -/
namespace Matching.Samples

open Rows

variable {Γ Δ : Ctx} {a z : Ty} {D : Nat → Type}

noncomputable def swapAt (x : Var Γ a) (v : Var Δ a) (r : Ren Γ Δ) : Ren Γ Δ := by
  classical
  exact fun {c} w =>
    if p : c = a then if (p ▸ w : Var Γ a) = x then p.symm ▸ v else r w else r w

theorem swap_here (x : Var Γ a) (v : Var Δ a) (r : Ren Γ Δ) :
    swapAt x v r x = v := by
  classical
  simp [swapAt]

theorem swap_away {x y : Var Γ a} (ne : y ≠ x) (v : Var Δ a) (r : Ren Γ Δ) :
    swapAt x v r y = r y := by
  classical
  simp [swapAt,ne]

def addRen (x : Var Γ a) (r : Ren Γ Γ) : Ren (a :: Γ) Γ
  | _, .vz => x
  | _, .vs w => r w

theorem old_pair (x y : Var Γ a) (ne : x ≠ y) :
    ∃ (ρ : Ren (a :: Γ) Γ) (τ : Ren Γ (a :: Γ)),
      ∀ (e : Assignment D (a :: Γ)), e (.vs x) = e (.vs y) →
        ∀ {z}, ∀ w : Var (a :: Γ) z, e (τ (ρ w)) = e w := by
  classical
  let r : Ren Γ Γ := swapAt x y (fun v => v)
  let τ : Ren Γ (a :: Γ) := swapAt x .vz (fun v => .vs v)
  refine ⟨addRen x r,τ,?_⟩
  intro e h c w
  cases w with
  | vz =>
    change e (swapAt x .vz (fun v => .vs v) x) = _
    rw [swap_here]
  | vs v =>
    by_cases q : c = a
    · subst c
      by_cases p : v = x
      · subst v
        change e (swapAt x .vz (fun u => .vs u) (swapAt x y (fun u => u) x)) = _
        rw [swap_here,swap_away (Ne.symm ne)]
        exact h.symm
      · change e (swapAt x .vz (fun u => .vs u) (swapAt x y (fun u => u) v)) = _
        rw [swap_away p,swap_away p]
    · simp [addRen,r,τ,swapAt,q]

theorem new_pair (x : Var Γ a) :
    ∃ (ρ : Ren (a :: Γ) Γ) (τ : Ren Γ (a :: Γ)),
      ∀ (e : Assignment D (a :: Γ)), e .vz = e (.vs x) →
        ∀ {z}, ∀ w : Var (a :: Γ) z, e (τ (ρ w)) = e w := by
  refine ⟨addRen x (fun v => v),fun v => .vs v,?_⟩
  intro e h c w
  cases w with
  | vz => exact h.symm
  | vs => rfl

theorem fold_pair (same : Γ = Δ) (x y : Var (a :: Γ) a) (ne : x ≠ y) :
    ∃ (ρ : Ren (a :: Γ) Δ) (τ : Ren Δ (a :: Γ)),
      ∀ (e : Assignment D (a :: Γ)), e x = e y →
        ∀ {z}, ∀ w : Var (a :: Γ) z, e (τ (ρ w)) = e w := by
  subst Δ
  cases x with
  | vz =>
    cases y with
    | vz => exact (ne rfl).elim
    | vs y => exact new_pair y
  | vs x =>
    cases y with
    | vz =>
      obtain ⟨ρ,τ,p⟩ := new_pair (D := D) x
      exact ⟨ρ,τ,fun e h => p e h.symm⟩
    | vs y => exact old_pair x y (fun e => ne (congrArg Var.vs e))

theorem collide {X Y : Type} (l : List X) (A : Table Y) (f : X → Y)
    (nd : l.Nodup) (big : A.rows.length < l.length) : ∃ x y, x ≠ y ∧ f x = f y := by
  apply Classical.byContradiction
  intro no
  have q : (l.map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun {x y} h e => no ⟨x,y,h,e⟩) nd)
  have s : (l.map f).length ≤ A.rows.length := q.length_le_of_subset (fun _ _ => A.covers _)
  rw [List.length_map] at s
  exact Nat.not_lt_of_ge s big


namespace Chart
variable {F : Frame} {b d r : Nat} {K : Sig} {h : 2 ≤ d}
  {G : Chart F b} {t u : G.State} {c : Ty}

/-- Counting full value columns is safe. The paper gives a smaller
count by choosing class representatives. -/
def slots (F : Frame) (a : Ty) (r : Nat) :=
  (((Table.ofList (List.finRange r) List.mem_finRange).fn (F.table a)
    (F.interp a 0)).rows.length)

theorem fold (m : G.need u c) (same : G.ctx t = G.ctx u)
    (xs : List (Var (a :: G.ctx t) a)) (nd : xs.Nodup) (big : slots F a r < xs.length)
    (l : List (Fin (G.n t) × F.Value a)) (len : l.length ≤ r) :
    G.RetractsOn t a c (fun i y => (i,y) ∈ l) := by
  let A := (Table.ofList (List.finRange r) List.mem_finRange).fn (F.table a) (F.interp a 0)
  let f (x : Var (a :: G.ctx t) a) (k : Fin r) : F.Value a :=
    match l[k.val]? with
    | none => F.interp a 0
    | some p => extend p.2 (G.row t p.1) x
  obtain ⟨x,y,ne,eq⟩ := collide xs A f nd big
  obtain ⟨ρ,τ,p⟩ := fold_pair (D := F.Base) same x y ne
  refine ⟨u,m,ρ,τ,?_⟩
  intro i z hl
  obtain ⟨j,lt,e⟩ := List.mem_iff_getElem.mp hl
  have g := congrFun eq (⟨j,Nat.lt_of_lt_of_le lt len⟩ : Fin r)
  apply p (extend z (G.row t i))
  simpa only [f,List.getElem?_eq_getElem lt,e] using g

theorem recycle (full : G.Full K h) (ip : G.Interpolates K h t a c r)
    (m : G.need u c) (same : G.ctx t = G.ctx u)
    (xs : List (Var (a :: G.ctx t) a)) (nd : xs.Nodup)
    (big : slots F a r < xs.length) : G.Local K h t a c :=
  bounded full ip fun l len _ => fold m same xs nd big l len

end Chart
end Matching.Samples
