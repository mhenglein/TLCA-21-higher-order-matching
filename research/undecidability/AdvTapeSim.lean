import AdvTapeCode

/-! Simulate exactly as many tape steps as the tree program chooses.
The last state has to be the requested halting state. -/
namespace Matching.Adversary.Run.Tape

open Source
open Run.Tree
variable {I X Y : Type} {s : I → Tree}
variable {M : Machine}

theorem event (M : Machine) (f : State M → Letter M → Tree) :
    Builds (config (M := M)) (fun q => f q.state q.scan) := by
  have h := Builds.input (config (M := M))
  exact table (x := Config.state) (y := Config.scan) h.left h.right.right.left f

theorem reached (M : Machine) (j : State M) :
    Bit (config (M := M)) (fun q => decide (q.state = j)) :=
  event M (fun a _ => truth (decide (a = j)))

theorem step_program (M : Machine) :
    Builds (config (M := M)) (fun q => config (advance q)) := by
  have stop : Bit (config (M := M)) halted := (reached M M.yes).or (reached M M.no)
  let r := fun q : Config M => M.next q.state q.scan
  let a := fun q : Config M => M.write q.state q.scan
  have byMove := move_program r a
    (event M (fun u v => code (M.next u v))) (event M (fun u v => code (M.write u v)))
  have check := fun d => event M (fun u v => truth (decide (M.move u v = d)))
  have l : Bit (config (M := M)) (fun q => decide (M.move q.state q.scan = .left)) := check .left
  have m : Bit (config (M := M)) (fun q => decide (M.move q.state q.scan = .right)) := check .right
  have go := l.cond (byMove .left) (m.cond (byMove .right) (byMove .stay))
  refine (stop.cond (Builds.input _) go).congr ?_
  intro q
  cases h : M.move q.state q.scan <;>
    by_cases e : halted q = true <;> simp [advance,e,h,r,a]

theorem orbit {e : X → Tree} {step : X → X} {p : Prog}
    (h : ∀ x, Maps p (e x) (e (step x))) (x : X) (u : Tree) :
    Path (Eval p) (e x) u ↔
      ∃ y, Path (fun a b => b = step a) x y ∧ u = e y := by
  constructor
  · intro k
    generalize v : e x = w at k
    induction k generalizing x with
    | stop => exact ⟨x,.stop,v.symm⟩
    | next a _ ih =>
      subst_vars
      have l := (h x).eq a
      obtain ⟨y,j,b⟩ := ih (step x) l.symm
      exact ⟨y,.next rfl j,b⟩
  · rintro ⟨y,k,rfl⟩
    induction k with
    | stop => exact .stop
    | @next x _ _ a _ ih =>
      exact .next (((h x) _).mpr (congrArg e a)) ih

theorem simulate (M : Machine) (b : Bool) :
    ∃ p : Prog, ∀ w, Accepts p (cells truth w) ↔ Stops M w b := by
  obtain ⟨init,ini⟩ := start_program M
  obtain ⟨step,mov⟩ := step_program M
  obtain ⟨probe,endTest⟩ := reached M (final M b)
  refine ⟨.seq init (.seq (.star step) (test probe true)),?_⟩
  intro w
  constructor
  · rintro ⟨u,t,r,x,path,check⟩
    have v := (ini w).eq r
    subst t
    obtain ⟨y,j,rfl⟩ := (orbit (e := config) (step := advance) mov _ _).mp path
    exact ⟨y,j,of_decide_eq_true ((test_iff (endTest y)).mp check).1⟩
  · rintro ⟨y,k,e⟩
    refine ⟨config y,_,(ini w).out,config y,?_,?_⟩
    · exact (orbit (e := config) (step := advance) mov _ _).mpr ⟨y,k,rfl⟩
    · exact (test_iff (endTest y)).mpr ⟨decide_eq_true e,rfl⟩

end Matching.Adversary.Run.Tape
