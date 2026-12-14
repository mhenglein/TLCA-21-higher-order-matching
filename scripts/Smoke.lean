import CallCount
import SampleFold
import LimitTest
import ColumnTest
import PieceTests
import CallTags
import CallChecks
import FeedCases
import DelayedZero
import OneTarget
import SharedExamples
import HiddenBodies
import Endpoints
import LeafTies
import FactorTests
import Whole
import Two
import Cycle
import Tight
import Family
import DemandExamples
import DependentCall
import Classify
import Literal
import HiddenNo
import DepthCases
open Matching Matching.Examples
def one : Problem := ⟨[A],A,.var .vz,.con 3⟩
def other : Problem := ⟨[A],A,.app (.lam (.con 2)) (.var .vz),.con 3⟩
#eval solveLow one
#eval solveLow other
#eval solveThird one
#eval solveThird other
#eval solveFourth one
#eval solveFourth other
#eval [0,1,2].map (search loopProblem)
#eval [0,1,2,3].map (search rigidProblem)
#eval [0,1,2,3].map (search twoSorts)
#eval [0,1,2,3].map (search probe)
#eval [0,1,2,3].map (search mismatch)
#eval [0,1,2,3].map (search erased)
#eval nf (sub (push witness empty) probe.lhs)
#eval nf probe.rhs
#eval Counting.ids (Counting.packed 4)
#eval check (.app (Counting.packed 2) (Interpolation.close Counting.left)) (Counting.right 2)
#eval Live.solve one 0
#eval Live.solve other 0
#eval Reuse.trips (Counting.chain 4 0)
#eval [0,1,2].map (fun w => Live.narrow w (Counting.answer 4))

#eval AtomPath.solveSorted one
#eval AtomPath.solveSorted other
#eval [loopProblem, AtomPath.cyclic, fifthProblem].map AtomPath.sorted
#eval AtomPath.fuel AtomPath.cyclic

open Matching.AtomPath
#eval [branchDepth (nf leaf.rhs),changes 0 (code (Interpolation.pack A leafSub))]
def traceExample (n : Nat) : Nat × Nat × Bool :=
  let p := Alternating.problem n
  let t := Interpolation.pack (Alternating.T (n+1)) (push (Alternating.witness n) empty)
  (branchDepth (nf p.rhs),changes p.result.result (code t),
    check (.app t (Interpolation.close p.lhs)) p.rhs)
#eval [0,1,2,3].map traceExample

def widthExample (n : Nat) : Nat × Bool × Bool × Bool :=
  let p := Recall.instanceAt n
  let t := Recall.solution n
  (branchDepth (nf p.rhs),Live.narrow n t,Live.narrow (n+1) t,
    check (sub (push t empty) Counting.left) (Recall.target n))
#eval [0,1,2,3].map widthExample

#eval [0,1].map (Demand.decide? one)
#eval [one,other].map (fun p => Demand.decide? p (Demand.maximum p))
#eval [one,other].map Demand.sufficientTests

def testH (x : Tm [] Counting.H) :=
  (Demand.access Demand.Reentry.F Counting.H).1 (Demand.Reentry.F.denote x)
#eval [Demand.Dispatch.send Counting.D 1,Counting.tester 1,Demand.Reentry.again].map testH

#eval [one,other].map Focus.check?
#eval [Demand.Reentry.again,Focus.Repeat.simple,Demand.Reentry.back].map testH
#eval [Demand.Reentry.problem,Focus.Repeat.before].map
  (fun p => Focus.safeAt 0 (Focus.mark 0 p.result) (nf p.rhs))
#eval [Focus.Repeat.before.lhs,Focus.Repeat.after.lhs].map (fun t => check t Focus.Repeat.twice)

open Matching.Focus.Branches in
def twoExamples (n : Nat) :=
  let b := Demand.Dispatch.level n
  let u := readBoth b
  let out := (Focus.simplify 0 (left b)).out
  (check out (plain b), check (sub (push u empty) (left b)) (target 1 2),
    check (sub (push u empty) out) (target 1 2), check (sub (push u empty) out) (target 2 1))
#eval [0,1,2,3].map twoExamples

#eval [Demand.Reentry.problem, Demand.Reentry.ask Demand.Reentry.back, one, other].map Focus.answer?
#eval [Focus.Repeat.before, Demand.Reentry.problem, Demand.BoundTarget.problem].map
  (fun p => (Focus.visits 0 p.result (nf p.rhs),Focus.can 0 p.rhs))
open Matching.Focus.DepthCases in
#eval [goal,captured].map (fun t => (Focus.can 0 t,Focus.can 1 t))
open Matching.Focus.DepthCases in
#eval [positive,negative].map (fun v => Focus.answer? (Focus.problem v goal))
open Matching.Focus.DepthCases in
#eval [mixed, Focus.residual mixed].map (fun p => (p.unknowns.length,AtomPath.sorted p))

open Matching.Demand.BoundTarget in
#eval [problem.lhs,negative.lhs].map (fun v =>
  check (sub (push (.lam (ident A _)) empty) v) target)

#eval [Focus.constantTest (Tm.app (Tm.var .vz : Tm [Counting.Y] Counting.Y) Demand.Reentry.back) 4,
  Focus.constantTest (Tm.con 2 : Tm [Counting.Y] A) 4]

#eval [one,other].map Cellular.answer?
open Matching.Demand.BoundTarget in
#eval [problem,negative].map (fun p => (Cellular.shells p,Cellular.widthLimit p,
  Cellular.conflict p,search p 3,Cellular.test p 3))
open Matching.Cellular.Examples in
#eval [6,7].map (fun n => (Cellular.shells (shared n),Cellular.widthLimit (shared n),
  check (sub (push (.lam (ident A _)) empty) (shared n).lhs) (goal n)))
open Matching.Cellular.Constructor in
#eval [positive,negative].map (fun p => (Cellular.shells p,Cellular.conflict p,search p 3))

open Matching.Cellular.Constructor in
#eval [positive,negative].map (fun p =>
  (Project.accepts p,Project.conflict p,Project.answer? p 3))

open Matching.Middle in
#eval [positive,negative].map (fun p =>
  (Project.accepts p,Project.conflict p,search (Project.reduced p) 3,search p 3))

open Matching.Parameter in
#eval [ident A [],unary 0 2,unary 0 1].map (fun t => answer? t (unary 0 1))

open Matching.Parameter in
#eval [decideAll [] (unary 0 1),decideAll [key 0 1] (unary 0 1),
  decideAll [key 1 1] (unary 0 1),decideAll (symbols Middle.target) Middle.target]

open Matching.Parameter in
#eval [ident A [],.lam (Middle.fork (.con 0) (Middle.fork (.con 0)
    (Middle.fork (.var .vz) (.con 0))))].map (fun t => answer? t Middle.target)

open Matching.Tally.LeafTies in
#eval [none,some 8,some 0].map (fun x =>
  (check (sub (subAt x) trial.lhs) trial.rhs,
   Tally.mass (Tally.copies (B,x)) (subAt x),
   Tally.total (Tally.copies (B,x)) A (nf Tally.LeafTies.right),
   Tally.extra (code (Interpolation.pack A (subAt x)))))

open Matching.Tally.LeafTies in
#eval (Tally.mass Tally.slots (subAt none),Tally.total Tally.slots A (nf trial.rhs),
  Visibility.heads (nf trial.rhs))

open Matching.Recall in
#eval [0,1,2,3].map (fun n => (Tally.mass Tally.slots (push (solution n) empty),
  StretchWidth.target (instanceAt n) n,StretchWidth.bound (instanceAt n) n))

open Matching.Recall in
#eval [0,1,2,3].map (fun j => (Live.width (replay j),StretchWidth.recent (some 1) (replay j)))

open Matching.Exposure in
#eval [Middle.positive,Middle.negative].map (fun p =>
  (hidden p, eligible p, (menu Middle.target Counting.D).length, try? p 3))

open Matching.Exposure in
#eval [false,true].map (fun z =>
  (ready (nested z), profile (nested z), (residuals (nested z)).length, solve (nested z)))

open Matching.Exposure in
#eval [0,1,2,3].map (fun n => (body (large n),
  check (sub (push (large n) empty) Middle.positive.lhs) Middle.target))

open Matching.Exposure Matching.Exposure.Varying in
#eval [false,true].map (fun z => let p := exampleAt z
  (hidden p, (step p).isSome, eligible p, direct z))

open Matching.Exposure.Varying in
#eval [Shared.passes g, Shared.passes Exposure.Varying.ignore]

open Matching.PathWords Matching.PathWords.Cases in
#eval [false,true].map (fun t => let p := family t 2
  (budget p, p.unknowns.map Ty.order, (reduced p).unknowns.map Ty.order,
   AtomPath.sorted p, accepts p))

open Matching.TargetTypes in
#eval [PathWords.budget skip, chopped, PathWords.tree (ident back [])]

open Matching.TargetTypes in
#eval [PathWords.budget skip, chopped].map (fun p => (PathWords.trim p Op).order)

open Matching.TargetTypes Matching.TargetTypes.Example in
#eval [false,true].map (fun m => let p := start m
  (p.unknowns.map Ty.order, (restrict p).unknowns.map Ty.order,
   check (sub (push Example.yes empty) (small m).lhs) (small m).rhs))

open Matching.TargetTypes Matching.TargetTypes.Example in
#eval [check (Matching.trim (symbols clash.rhs) clash.lhs) clash.rhs,
  check (restrict clash).lhs (restrict clash).rhs]

open Matching.Frontier Matching.Counting Matching.Recall Matching.Visibility in
#eval [0,1,2].map (fun k =>
  let u := solution 2
  let σ : Sub [Y] [] := push u (empty : Sub [] [])
  let i := (Var.vz : Var [Y] Y)
  let p := Delayed.problem 2
  let test := fun (c : Scope (Frontier.alphabet p) [] Y) =>
    Frontier.check k c closedRoles false none u
  (test (focus p σ i), test (varying p σ i Counting.left)))

open Matching.Frontier.Delayed Matching.GroundSite Matching.Recall Matching.Counting in
#eval [0,1,2].map (fun n =>
  let σ : Sub [Y] [] := push (solution n) (empty : Sub [] [])
  let ps := branches (circuit 1) (target n)
  (ps.length, ps.any (fun p => Matching.check (sub σ p.left) p.right),
   Matching.check (sub σ lhs) (target n),
   Matching.check (sub σ Counting.left) (target n)))

open Matching.GroundSite Matching.Frontier.Delayed in
#eval [0,1,2,3].map (fun m =>
  ((branches (circuit m) (.con 0)).length,
   (branches (circuit m) (bin 5 (.con 6) (.con 7))).length))

open Matching.RepeatedFeed Matching.RepeatedFeed.Cases in
#eval [0,1,2].map (fun n =>
  ((high 0 0 0 n).order, accepts A A A n (large n false), accepts A A A n (large n true),
    Matching.check (lower A A A n (large n false)) (small false)))

open Matching.RepeatedFeed Matching.RepeatedFeed.Cases in
#eval [accepts A A A 1 once, accepts A A A 1 ignored]

open Matching.Permissions Matching.Permissions.Checks in
#eval [0,1,2,3,4].map (fun n => (budget (chain n), (needed (chain n) (sample n)).length))

open Matching.Permissions Matching.Permissions.Checks in
#eval (needed twice chosen == keep,
  run 2 trial chosen (enabled keep) == nf twice.rhs,
  run 2 trial chosen (enabled [keep.head!]) == nf twice.rhs)

open Matching.Pieces in
#eval
  let body : Tm [A ⇒ A,A] A := .app (.var .vz) (.var (.vs .vz))
  let e : Sub [A ⇒ A,A] [A] := push (ident A [A]) (push (.var .vz) empty)
  let symbolic := sub (row 7 e) body
  let underBinder : Tm [A] (A ⇒ A) := .lam (.con 7)
  (nf symbolic, nf (plug (recover 7 e) symbolic), nf (sub e body),
    nf (plug (recover 7 e) underBinder))

#eval
  let good : Problem := ⟨[A ⇒ A],A,.app (.var .vz) (.con 0),.con 0⟩
  let bad : Problem := ⟨[A],A,.app (.con (a := A ⇒ A) 4) (.var .vz),.con 0⟩
  [ColumnTest.stage good [A] 2, ColumnTest.stage bad [A, A] 3, ColumnTest.stage other [] 1]

#eval
  let good : Problem := ⟨[A],A,.var .vz,.con 0⟩
  let bad : Problem := ⟨[A],A ⇒ A,.lam (.var (.vs .vz)),.lam (.var .vz)⟩
  (OneWorld.stage good 0, OneWorld.stage bad 0, OneWorld.refutes good 0)


private def laterMatch : Problem :=
  let i := Ty.atom 0
  ⟨[i],i,.var .vz,.app (.con (a := i ⇒ i) 1) (.con 2)⟩

#eval (OneWorld.stage laterMatch 0, OneWorld.stage laterMatch 1,
  LimitTest.solve laterMatch (fun _ _ _ => search_sound (n := 2) (by decide)))

#eval
  let i := Ty.atom 0
  let F := frame (.con 0 : Tm [] i)
  [0,1,2,3].map fun r => (Samples.Chart.slots F i r, Samples.Chart.slots F (i ⇒ i) r)

open Matching.CallDemand in
#eval
  let i := Ty.atom 0
  let j := Ty.atom 1
  let k := Ty.atom 2
  let G := ((i ⇒ i) ⇒ j) ⇒ j
  let target : Tm [] k := .app (.app (.con (a := j ⇒ j ⇒ k) 3) (.con 1)) (.con 2)
  let exam : Tm [G ⇒ j] j := .app (.var .vz) (.lam (.app (.var .vz) (.con 4)))
  let t : Tm [G ⇒ j] k := .app (.app (.con (a := j ⇒ j ⇒ k) 3) exam) (.con 2)
  let v : Tm [j ⇒ j] k := .app (.app (.con (a := j ⇒ j ⇒ k) 3)
    (.app (.var .vz) (.con 1))) (.app (.var .vz) (.con 2))
  let F := frame target
  let w : Sub [G ⇒ j] [] := push (.lam (.con 1)) empty
  let r : Sub [j ⇒ j] [] := push (.lam (.var .vz)) empty
  (cost F (fun _ => true) t, CallDemand.log F (fun _ => true) (values F w) t (start F k 0),
   cost F (fun _ => true) v, CallDemand.log F (fun _ => true) (values F r) v (start F k 0))
