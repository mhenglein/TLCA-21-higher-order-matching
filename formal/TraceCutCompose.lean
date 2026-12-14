import TraceCutFactor

/-! Gate composition for a selected branch only. The other
branch need not pass a test at this trial. -/
namespace Matching.TraceCut

open Cellular (run evalD raw add Le off)

variable {Γ : Ctx} {i : Nat} {g x y : Gate Γ i} {p : Trial Γ} {b c : Bool}

def fixedSide (b : Bool) : Gate Γ i := if b then .var .vz else .var (.vs .vz)

theorem fixed_side (p : Trial Γ) (b : Bool) : Takes (fixedSide (i := i) b) p b := by
  cases b <;> rfl

def nest (g x y : Gate Γ i) : Gate Γ i := feedGate g (fun j => .vs (.vs j)) x y

def into (p : Trial Γ) (x y : Gate Γ i) (c : Bool) : Cellular.Env (Pair Γ i) :=
  add (evalD x (lamp p i c)) (add (evalD y (lamp p i c)) p.light)

theorem swapped (g x y : Gate Γ i) (p : Trial Γ) (c : Bool) :
    run (nest g x y) (lamp p i c) = run g (into p x y c) := by
  unfold nest feedGate run
  rw [eval_sub]
  congr 1
  funext _ j
  cases j with
  | vz => rfl
  | vs j => cases j <;> rfl

theorem branch (e : Takes g p b) (h : Takes (picked b x y) p c) :
    Takes (nest g x y) p c := by
  unfold Takes
  rw [swapped]
  refine Cellular.monotone g (lamp p i b) (into p x y c) ?_ rfl e
  intro _ j
  cases j with
  | vz =>
    intro _ r
    cases b
    · cases r
    · exact h
  | vs j =>
    cases j with
    | vz =>
      intro _ r
      cases b
      · exact h
      · cases r
    | vs j => exact (p.light j).property.self _

theorem decide_branch {ps : List (Trial Γ)} {m v w : Trial Γ → Bool}
    (e : Tested ps g m) (l : ∀ p ∈ ps, m p = true → Takes x p (v p))
    (r : ∀ p ∈ ps, m p = false → Takes y p (w p)) :
    Tested ps (nest g x y) (fun p => picked (m p) (v p) (w p)) := by
  intro p h
  apply branch (e p h)
  dsimp only
  cases q : m p with
  | true => exact l p h q
  | false => exact r p h q

end Matching.TraceCut
