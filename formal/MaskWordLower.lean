import MaskWordPad
import MaskWordOpen

/-! Successful simultaneous derivation below the cut threshold. -/
namespace Matching.MaskWord

open Rows CallSource

variable {m n k : Nat}

theorem longer (hk : 6 ≤ k) (big : 4^k ≤ n) (next : n ≤ m+1) :
    Gives (grid M hk (env n m)) (T n) (fun i => G n (tag i)) := by
  apply abstract_word
  intro w r p x y u v
  obtain ⟨l,t,e⟩ := small_word w.small big (fun i => tag (r i)) x y
  obtain ⟨s,z⟩ := padding (m := m) l (by omega)
  have hg : Gives w (T m) (fun i => G m (tag (r i))) :=
    given_long (p (show (grid M hk (env n m)).given (T m) (fun i => G m (tag i)) from
      ⟨.vs .vz,rfl⟩))
  have args (j : Fin m) : Gives w D (fun i => pad (x i) (s j)) := by
    cases s j with
    | none => exact padded_id w
    | some a => exact given_long (u a)
  have h := use_word hg (fun i j => pad (x i) (s j)) args (given_long v)
  have eq : (fun i => feed (G n (tag (r i))) (x i) (y i)) =
      fun i => feed (G m (tag (r i))) (fun j => pad (x i) (s j)) (y i) := by
    funext i
    exact (e i).trans (simulate _ _ _ z).symm
  rw [eq]
  exact h

theorem accepted (hk : 6 ≤ k) (big : 4^k ≤ n) (next : n ≤ m+1) :
    Der K M.interp k (grid M hk (env n m)) O wanted true := by
  have g := longer hk big next
  have h : Gives (grid M hk (env n m)) (T n ⇒ O) (fun i => H n (tag i)) :=
    given_long ⟨.vz,rfl⟩
  have eq : wanted = fun i => H n (tag i) (G n (tag i)) :=
    funext (fun i => (satisfies n (tag i)).symm)
  rw [eq]
  exact application h g

end Matching.MaskWord
