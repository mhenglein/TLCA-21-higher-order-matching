import AdvPackLevels

/-! The finite score is exact on extracted positive data. In the
    other two uniform cases the first check rejects immediately. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

def mark : Kind → Model A → Model C
  | .close, h => h (count 2)
  | .guard, h | .hit, h => h (count 1)

def next : Kind → Model A → Model C → Model C
  | .hit, h => h
  | .close, _ | .guard, _ => id

def applyStep (k : Kind) (h : Model A) (x : Model C) : Model C :=
  let a := mark k h
  pass a (mult (mult a a) (next k h x))

def total (v : Results d 1) (l : List (Item (Fin d))) :=
  l.foldr (fun i x => applyStep i.1 (v i.2) x) (count 2)

theorem measured {w : Wire} {h : Model A} (a : Acts w h) (k : Kind) {x t}
    (b : Means x t) : Means (step k w x) (applyStep k h t) := by
  have l : Means (probe k w) (mark k h) := by
    cases k
    · exact a.map Means.double
    · exact a.map Means.unit
    · exact a.map Means.unit
  have r : Means (tail k w x) (next k h t) := by
    cases k
    · exact b
    · exact b
    · exact a.map b
  have j := (l.mul l).mul r
  obtain ⟨i,p,_⟩ := l
  unfold applyStep
  dsimp only
  rw [p,pass_pos]
  rw [p] at j
  exact j

theorem exact_total (p : ∀ r, Acts (f r) (v r)) (l : List (Item (Fin d))) :
    Means (score f l) (total v l) := by
  induction l with
  | nil => exact Means.double
  | cons i _ ih => exact measured (p _) i.1 ih

theorem reads_two {x t} (p : Means x t) :
    observeEnd t = some 2 ↔ x = two := by
  constructor
  · obtain ⟨i,rfl,rfl⟩ := p
    unfold observeEnd
    rw [read_count]
    intro e
    exact congrArg Level.of (Option.some.inj e : i.val = 2)
  · rintro rfl
    rw [p.small (by decide)]
    exact read_count 2

theorem total_iff (p : Term (language B) A v) :
    observeEnd (total v (script B P)) = some 2 ↔
      ∀ j ∈ trials B P, readAt j.input (v j.row) = some j.goal.num := by
  rcases term_view (d := 1) (basis B) p with bad|zero|⟨w,k,t⟩
  · have h : ∀ y, v (kill B) (count 2) id y = none :=
      bad (kill B) (fun _ => number two)
    have a : readAt two (v (kill B)) ≠ some 1 := by
      intro q
      have l := read_exact (realizes.app (term_closed (basis B) p (kill B)) (count_closed 2)) q
      have e := h (some 0)
      rw [l,id_count] at e
      cases e
    constructor
    · intro e
      change v (kill B) (count 2) id _ = some 2 at e
      exact nomatch (h _).symm.trans e
    · intro e
      exact (a (e ⟨kill B,two,one⟩ List.mem_cons_self)).elim
  · have h : v (kill B) (count 2) = count 0 :=
      zero (kill B) (fun _ => number two)
    constructor
    · intro e
      change v (kill B) (count 2) id (v (kill B) (count 2) _ (some 0)) = some 2 at e
      rw [h] at e
      cases e
    · intro e
      have q : v (kill B) (count 2) Powers.up (some 0) = some 1 :=
        e ⟨kill B,two,one⟩ List.mem_cons_self
      rw [h] at q
      cases q
  · obtain ⟨g,b,a⟩ := extract_gate k t
    exact (reads_two (exact_total a _)).trans ((passes b.shape).trans (read_pass a).symm)

end Matching.Adversary.Arena.Code.Pack
