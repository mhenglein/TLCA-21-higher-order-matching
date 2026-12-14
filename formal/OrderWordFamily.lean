import OrderWordSingle

/-! There is a test family for every input length. -/
namespace Matching.OrderWord

def ctx : Nat → Ctx
  | 0 => []
  | n+1 => D :: ctx n

def list : (n : Nat) → List (Letter (ctx n))
  | 0 => []
  | n+1 => .vz :: (list n).map Var.vs

theorem family (n : Nat) : Unary (ctx n) ∧ (list n).Nodup ∧
    (∀ i, i ∈ list n) ∧ (ctx n).length = n := by
  induction n with
  | zero =>
    exact ⟨(fun i => nomatch i),List.nodup_nil,(fun i => nomatch i),rfl⟩
  | succ n ih =>
    obtain ⟨u,m,q,r⟩ := ih
    simp only [list,ctx]
    refine ⟨?_,List.nodup_cons.mpr ⟨?_,?_⟩,?_,congrArg Nat.succ r⟩
    · intro a i
      cases i with
      | vz => rfl
      | vs i => exact u i
    · intro e
      obtain ⟨_,_,z⟩ := List.mem_map.mp e
      cases z
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ m
      intro i j a e
      cases e
      exact a rfl
    · intro i
      cases i with
      | vz => exact List.mem_cons_self
      | vs i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,q i,rfl⟩)

theorem unary_lower {Δ : Ctx} (palette : Δ ⊆ [D,O])
    (n : Nat) (E : Sub Δ (ctx n)) (d : Letter (ctx n) → Tm Δ D)
    (ok : Single (family n).1 (fun i => sub E (d i)) (list n)) :
    n ≤ countFns Δ := by
  have f : Fits 1 Δ := by
    intro a b m
    rcases List.mem_cons.mp (palette m) with r | r
    · cases r
      exact Nat.le_refl _
    · cases List.mem_singleton.mp r
  have u := single_width E d (family n).2.1 (family n).2.2.1 ok f
  rwa [(family n).2.2.2,Nat.one_mul] at u

end Matching.OrderWord
