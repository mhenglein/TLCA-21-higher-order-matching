import MaskWordSupply
import MaskWordReject
import CallChild

/-! There is no sufficient recovery budget for all such grids specified
by this frame, alphabet, context length and order bound. -/
namespace Matching.MaskWord

open CallSource CallDemand Rows

variable {n m k d : Nat}

theorem model (n m : Nat) (hd : 2 ≤ d) : Model M K hd (env n m) := by
  intro i A j
  obtain ⟨t,u,e⟩ := named n m i j
  change Inside M K hd A (env n m i j)
  rw [e]
  exact Ceiling.denoted u

theorem order_T (n : Nat) : (T n).order ≤ 3 := by
  induction n with
  | zero => exact Nat.le_succ 2
  | succ n ih =>
    rw [T,Ty.order]
    exact Nat.max_le.mpr ⟨Nat.le_refl _,ih⟩

theorem order_context (n m : Nat) {A : Ty} (i : Var (context n m) A) : A.order ≤ 4 := by
  cases i with
  | vz =>
    rw [Ty.order]
    exact Nat.max_le.mpr ⟨Nat.succ_le_succ (order_T n),by decide⟩
  | vs j =>
    cases j with
    | vz => exact Nat.le.step (order_T m)
    | vs j => cases j

def Recovers (hd : 2 ≤ d) (hk : 6 ≤ k) :=
  ∀ {Γ : Ctx}, Γ.length = 2 → (∀ {A}, Var Γ A → A.order ≤ 4) →
    ∀ (e : CallSource.Env M 6 Γ), (∀ i, ∀ {A} (j : Var Γ A), Named M K A (e i j)) →
    Model M K hd e → ∀ v, Der K M.interp k (grid M hk e) O v true →
    shows M O (fun _ => 0) v letters → Built M K e O (fun _ => 0) letters

theorem no_cutoff (hd : 2 ≤ d) (hk : 6 ≤ k) : ¬ Recovers hd hk := by
  intro p
  let n := 4^k+2
  obtain ⟨u,v,h,_⟩ := delay (n := n) hk (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  exact h (p (Γ := context n (n-1)) rfl (fun i => order_context _ _ i)
    (env n (n-1)) (fun i {_} j => named n (n-1) i j) (model _ _ hd) wanted u v)

end Matching.MaskWord
