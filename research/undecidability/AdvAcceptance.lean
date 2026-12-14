import AdvTrials
import AdvValid

/-! Observations at the counter. First rule out failure and zero
with just KILL, then recover exactly the three sorts of wire tests. -/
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

def readAt (x : Level) : Model Obs := fun v => v (count x.num) Powers.up (some 0)

def Accepted (B : Board (Fin d)) (P : Palette (Fin d)) (z : Tm [] (Goal (Box d))) :=
  ∀ i ∈ trials B P,
    execute (engine B P) (eval dark nil z) i.row (readAt i.input) = some i.goal.num

theorem read_exact {u : Model C} (c : closed C u)
    (h : u Powers.up (some 0) = some n) : u = count n := by
  obtain ⟨t,rfl⟩ := c
  have p : Conv t (numeral n) := Powers.recognize.mp h
  exact (p.semantic dark nil).trans (eval_n _ _)

theorem read_level {x y : Level} {f : Wire} {v : Model A} (h : Acts f v) (k : y.num < 3) :
    readAt x v = some y.num ↔ f x = y := by
  have q := h (number x)
  rw [grade_number] at q
  constructor
  · intro a
    obtain ⟨i,b,c⟩ := q
    have e : v (count x.num) = count i.val := b
    unfold readAt at a
    erw [e,read_count] at a
    have l : i.val = y.num := Option.some.inj a
    exact c.symm.trans ((congrArg Level.of l).trans y.onto)
  · intro a
    rw [a] at q
    have e : v (count x.num) = count y.num := q.small k
    unfold readAt
    erw [e,read_count]

theorem read_pass (p : ∀ r, Acts (f r) (v r)) :
    (∀ j ∈ trials B P, readAt j.input (v j.row) = some j.goal.num) ↔ Pass B (request B) f := by
  rw [all_trials]
  constructor
  · rintro ⟨k,h,l⟩
    refine ⟨fun {r} e => ?_,fun {r} e => ?_,?_⟩
    · exact ⟨(read_level (x := one) (y := one) (p r) (by decide)).mp (h _ e).1,
        (read_level (x := two) (y := two) (p r) (by decide)).mp (h _ e).2⟩
    · exact (read_level (x := one) (y := one) (p r) (by decide)).mp (l _ e)
    · exact (read_level (x := two) (y := one) (p _) (by decide)).mp k
  · intro h
    refine ⟨(read_level (x := two) (y := one) (p _) (by decide)).mpr h.close,?_,?_⟩
    · exact fun r e => ⟨(read_level (x := one) (y := one) (p r) (by decide)).mpr (h.yes e).1,
        (read_level (x := two) (y := two) (p r) (by decide)).mpr (h.yes e).2⟩
    · exact fun r e => (read_level (x := one) (y := one) (p r) (by decide)).mpr (h.no e)

theorem nonzero (p : Term (language B) A v) (h : readAt two (v (kill B)) = some 1) :
    ∃ f, Gate B f ∧ ∀ r, Acts (f r) (v r) := by
  have c := term_closed (basis B) p (kill B)
  have l : v (kill B) (count 2) = count 1 :=
    read_exact (realizes.app c (count_closed _)) h
  have a : ValueAt (d := 1) v (kill B) (fun _ => number two) = count 1 := l
  rcases term_view (d := 1) (basis B) p with bad|zero|⟨f,k,t⟩
  · have j := bad (kill B) (fun _ => number two) (some 0)
    erw [a,id_count] at j
    cases j
  · have j := (zero (kill B) (fun _ => number two)).symm.trans a
    have b := congrFun (congrFun j Powers.up) (some 0)
    cases b
  · exact extract_gate k t

end Matching.Adversary.Arena.Code
