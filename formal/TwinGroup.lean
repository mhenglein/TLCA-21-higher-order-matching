import TwinLong

namespace Matching.Twin

open Examples
open TraceCut (Least Ordered United)
open Cellular (Le zero Real)

variable {Γ : Ctx}

def Runs (z : Slots Γ) (e : Assignment Tree Γ) :=
  (∀ h, e z.c (make Choice.d h) = times h) ∧
  ∀ p x, e z.v (make Choice.d p) (fun u v =>
    e z.y (fun k => e z.s u k (k x)) (fun r => v (r Choice.d))) = p x

theorem reads (n : Nat) (z : Slots Γ) (e : Assignment Tree Γ) (r : Runs z e) :
    eval rigid e (build false (List.replicate n Choice.useBoth) z) = e z.h (e z.x) := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih =>
    have h (p q u v k) : Runs (below z) (deeper e p q u v k) := r
    have w (p q u v k) :
        eval rigid (deeper e p q u v k) (build false (List.replicate n Choice.useBoth) (below z)) =
        q (e z.x) := ih _ _ (h p q u v k)
    rw [List.replicate_succ,build,evaluate]
    have endEq : times (e z.h) (fun p q => p (q (e z.x))) = e z.h (e z.x) := rfl
    refine (congr (r.1 (e z.h)) ?_).trans endEq
    funext p q
    refine Eq.trans ?_ (r.2 p (q (e z.x)))
    apply congrArg (e z.v (make Choice.d p))
    funext u v
    apply congrArg (fun m => e z.y m (fun r => v (r Choice.d)))
    funext k
    exact congrArg (e z.s u k) (congrArg k (w p q u v k))

theorem actual (s : Test) : Runs top (trial s).actual := by
  cases s <;> exact ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem solves (n : Nat) : Works (original (n+1)) := by
  constructor
  · intro s
    apply conv_iff.mpr
    exact ((trial s).normal (original (n+1))).trans (congrFun (reads _ _ _ (actual s)) 2)
  · apply conv_iff.mpr
    rw [original,List.replicate_succ,build]
    rfl

def short : Tm Params A :=
  .app (.app (.app (.var top.s) (eta top.h)) (eta top.h)) (.var top.x)

theorem brief : Long short ∧ Ground.expense short = 0 ∧ Works short := by
  refine ⟨.base (.app (.app (.app (.var _) (long_eta _)) (long_eta _)) (.base (.var _))),
    rfl,?_,conv_iff.mpr rfl⟩
  intro s
  cases s <;> exact conv_iff.mpr rfl

theorem low (a : Ty) (v : Cellular.V a) : Le 0 a (zero a) v := by
  induction a with
  | atom => exact fun _ h => nomatch h
  | arr _ _ _ ih => exact fun _ _ _ => ih _

theorem least : Least 0 group := by
  intro a j
  refine ⟨blind,by simp [group],?_⟩
  intro p m
  have lower : (blind.light j).val = zero a ∨ ∀ q ∈ group, q.light j = blind.light j := by
    cases j with
    | vz =>
      right
      intro q t
      simp only [group,List.mem_cons,List.not_mem_nil,or_false] at t
      rcases t with rfl | rfl | rfl | rfl <;> rfl
    | vs j =>
      left
      cases j with
      | vz => rfl
      | vs j =>
        cases j with
        | vz => rfl
        | vs j =>
          cases j with
          | vz => rfl
          | vs j =>
            cases j with
            | vz => rfl
            | vs j =>
              cases j with
              | vz => rfl
              | vs j => cases j
  rcases lower with t | t
  · rw [t]; exact low _ _
  · rw [t p m]; exact Real.self (blind.light j).property _

theorem ordered : Ordered 0 group := TraceCut.below least
theorem united : United 0 group := TraceCut.of_ordered ordered

end Matching.Twin
