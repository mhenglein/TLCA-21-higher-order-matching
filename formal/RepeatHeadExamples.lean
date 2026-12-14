import RepeatHeadProblem
import RepeatHeadTwin
import TwinGroup

namespace Matching.RepeatHead

open Examples (A)
open Counting (D)
open Twin (Params top group original below Test Slots Under)
open Visit (Minimum cost)
open Visibility (heads)

/-- Two interleaved repeated variables. The third use of the
first binder contributes another unit, not a pair count. -/
def interleaved : Tm [D,D,A] A :=
  let h : Tm [D,D,A] D := .var .vz
  let k : Tm [D,D,A] D := .var (.vs .vz)
  let x : Tm [D,D,A] A := .var (.vs (.vs .vz))
  .app h (.app k (.app h (.app k (.app h x))))

theorem three : Long interleaved ∧ count interleaved = 3 := by
  constructor
  · exact .base (.app (.var _) (.base (.app (.var _) (.base (.app (.var _)
      (.base (.app (.var _) (.base (.app (.var _) (.base (.var _)))))))))))
  · rfl

theorem supplied (s : Test) : Active s top (load (Twin.trial s).give) := by
  intro h w
  cases s <;> rfl

theorem signals : ∀ r ∈ group, Signal top true r := by
  intro r p
  simp only [group,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl|rfl
  · exact .inl ⟨_,supplied _⟩
  · exact .inl ⟨_,supplied _⟩
  · exact .inl ⟨_,supplied _⟩
  · exact .inr ⟨rfl,fun _ _ => rfl⟩

theorem path_chain (z : Slots Γ) (n : Nat) :
    Path z (Twin.build false (List.replicate n Choice.useBoth) z) n := by
  induction n generalizing Γ with
  | zero => exact .stop _ _
  | succ n ih =>
    rw [List.replicate_succ,Twin.build]
    exact .block z.h (ih (below z))

theorem original_path (n : Nat) : Path top (original n) n :=
  path_chain top n

theorem group_cost {t : Tm Params A} (w : Twin.Works t) : cost group t = 7 := by
  have on (s) : heads (nf (sub (Twin.trial s).give t)) = 2 := by
    rw [Twin.trial,Conv.same_nf (w.1 s)]; rfl
  have off : heads (nf (sub Twin.blind.give t)) = 1 := by
    rw [Twin.blind,Conv.same_nf w.2]; rfl
  simp only [cost,group,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,on,off]
  rfl

theorem four {t : Tm Params A} {K : Sig} {n : Nat}
    (p : Minimum K group t) (l : Long t) (g : Uses K t)
    (w : Twin.Works t) (h : Path top t n) : n ≤ 4 := by
  have b := blocks p l g signals h
  rw [group_cost w] at b
  change n + 4 ≤ 7 + 1 at b
  omega

end Matching.RepeatHead
