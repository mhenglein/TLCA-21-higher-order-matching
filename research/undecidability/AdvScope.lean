import AdvProblem

/-! The unbounded parameter is the palette size. There is one unknown,
of order eight when atoms have order one. The test count is cubic. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

theorem box_order (d) : (Box d).order ≤ 4 := by
  induction d with
  | zero => decide
  | succ d h =>
    change max 4 (Box d).order ≤ 4
    omega

theorem unknown_order (d) : (Unknown d).order = 8 := by
  have h := box_order d
  have k : (Halt (Box d)).order = 6 := by
    change max ((Box d).order + 1) 6 = 6
    omega
  have c : (Child (Box d)).order = 6 := by
    change max ((Box d).order + 1) (Halt (Box d)).order = 6
    rw [k]; omega
  have s : (Step (Box d)).order = 7 := by
    change max ((Box d).order + 1) (max ((Box d).order + 1)
      (max ((Child (Box d)).order + 1) 6)) = 7
    rw [c]; omega
  change max ((Box d).order + 1) (max ((Halt (Box d)).order + 1)
    (max ((Step (Box d)).order + 1) (max ((Step (Box d)).order + 1)
      (max ((Step (Box d)).order + 1) 6)))) = 8
  rw [k,s]
  omega

theorem one_unknown (M : Queue.Machine m) :
    (instanceOf M).unknowns = [Unknown (m+9)] ∧ (Unknown (m+9)).order = 8 ∧
      (instanceOf M).result = Bundle Target ∧ (instanceOf M).result.order = 7 :=
  ⟨rfl,unknown_order _,rfl,rfl⟩

theorem pair_count (P : Palette D) : P.pairs.length = P.all.length * P.all.length := by
  simp only [Palette.pairs,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat]

theorem trial_count (B : Board D) (P : Palette D) :
    (trials B P).length = 1 + (4 + P.all.length * P.all.length) * 2 +
      P.all.length * (1 + P.all.length * P.all.length) := by
  simp only [trials,acceptRows,guardRows,profiles,List.length_cons,List.length_nil,
    List.length_flatMap,List.length_append,List.length_map,pair_count,
    List.map_const',List.sum_replicate_nat]
  rw [Nat.add_comm 1 (P.all.length * P.all.length)]
  omega

end Matching.Adversary.Arena.Code
