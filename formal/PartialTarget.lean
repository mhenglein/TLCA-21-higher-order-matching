import OutputCut
import Probes

/-! The ordinary target model can discard intermediate results. Close
    its pool under replacing any subtree by the blank, so every cut
    of a successful test has a defined observation. -/
namespace Matching.Frontier
open TargetAlphabet

def prunings (j : Nat) : Code → List Code
  | .lam t => .con j :: (prunings j t).map Code.lam
  | .app a f t => .con j :: (prunings j f).flatMap fun g =>
      (prunings j t).map (Code.app a g)
  | c => [.con j,c]

variable {j : Nat} {c d : Code} {K : Sig} {Γ : Ctx} {a b : Ty}

theorem intact (j : Nat) (c : Code) : c ∈ prunings j c := by
  induction c with
  | var | con => exact List.mem_cons_of_mem _ List.mem_cons_self
  | lam _ h => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h,rfl⟩)
  | app _ _ _ p q =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,p,List.mem_map.mpr ⟨_,q,rfl⟩⟩)

theorem pruned (p : Fills j c d) : c ∈ prunings j d := by
  induction p with
  | hole d => cases d <;> exact List.mem_cons_self
  | same => exact intact _ _
  | lam _ h => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h,rfl⟩)
  | app _ _ _ l r =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,l,List.mem_map.mpr ⟨_,r,rfl⟩⟩)

def model (j : Nat) (d : Code) : Frame :=
  let all := prunings j d
  ⟨all.flatMap Code.parts, peak (all.map Code.binders) + 1⟩

theorem fits (p : Fills j c d) : (model j d).Fits 0 c := by
  refine ⟨fun _ h => List.mem_flatMap.mpr ⟨_,pruned p,h⟩,?_⟩
  rw [Nat.zero_add]
  exact Nat.lt_succ_of_le (le_peak (List.mem_map.mpr ⟨_,pruned p,rfl⟩))

theorem observes (t : Tm [] a) (p : Fills j (nf t) d) :
    (model j d).observe t = some (nf t) :=
  ((model j d).accurate_nf t).2 (fits p)

theorem put_equal (F : Frame) (σ : Sub Γ []) (x : Var Γ a)
    {t u : Tm [] a} (h : F.denote t = F.denote u) (i : Var Γ b) :
    F.denote (put σ x t i) = F.denote (put σ x u i) := by
  induction x generalizing b with
  | vz => cases i with
    | vz => exact h
    | vs => rfl
  | vs x ih => cases i with
    | vz => rfl
    | vs i => exact ih (fun i => σ (.vs i)) h i

theorem substitute (F : Frame) (σ : Sub Γ []) (x : Var Γ a) (v : Tm Γ b)
    {t u : Tm [] a} (h : F.denote t = F.denote u) :
    F.observe (sub (put σ x t) v) = F.observe (sub (put σ x u) v) := by
  have e : F.denote (sub (put σ x t) v) = F.denote (sub (put σ x u) v) := by
    rw [Frame.denote,Frame.denote,eval_sub,eval_sub]
    congr 1
    funext _ i
    exact put_equal F σ x h i
  rw [Frame.observe,Frame.observe,e]

end Matching.Frontier
