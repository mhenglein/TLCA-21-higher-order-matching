import AdvTable

/-! # Printing the entire matching equation -/

/-! Compute the bodies under the answer binders, including the extra
ghost call and any repeated pairs. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}
variable {x y : Channel (width c)} {u' : ∀ i, Both (width c i) → Raw}
open Colours (Hue)
variable {z : I → Raw} {mode : Modes (width c)}

theorem bKeep (k : Num s k') (b : Builds s f) (p : Builds s g) :
    Builds s (fun i => keepR (k' i) (f i) (g i)) :=
  bBind C (bApp (bApp (bClosed (watchTm 1) k.succ) b) (bApp p (bName k)))

theorem bSample (n : Num s d') (k : Num s k') (b : Builds s f) :
    Builds s (fun i => sampleR (d' i) (k' i) (f i)) :=
  bSupply n b (q := fun i _ => unitR (k' i)) (fun r e _ _ => bUnit (k.pull r e))

theorem bDone (h : Control s c) (k : Num s k') (l : Builds s f)
    (w : ModeOK s (width c) mode) :
    Builds s (fun i => doneR (arena (c i)) (mode i) (k' i) (f i)) :=
  bGuard (Num.fixed _ 1) k
    (bKeep k.succ (bSample (controlWidth h) k.succ.succ l)
      (bBind C (bFinish h k.succ.succ.succ l (bName k.succ.succ) w f
        (fun i _ => identityR (k' i+3)))))

theorem bJoin (h : Control s c) (k : Num s k') (l : Builds s f) (r : Builds s g)
    (w : ModeOK s (width c) mode) (a : Act) {u : ∀ i, Links (width c i)}
    (v : ∀ {time}, Num s time → Table s (width c) (fun i j => u i j (time i))) :
    Builds s (fun i => joinR (arena (c i)) (palette (c i)) (mode i) a (k' i) (f i) (g i)
      (u i)) := by
  have n := controlWidth h
  have k2 := k.succ.succ
  have k4 := k2.succ.succ
  have ghost := v k4 id (Builds.input _) (fun i =>
    ((arena (c i)).ghost,(arena (c i)).ghost)) (bPair (ghostPixel h) (ghostPixel h))
  exact bGuard (Num.fixed _ 1) k (bKeep k.succ (bSample n k2 l)
    (bKeep k2 (bSample n k2.succ r) (bKeep k2.succ (bApp ghost (bUnit k4))
      (bBind C (bVisit h k4.succ l r (bName k4) (v k4.succ) a w)))))

theorem bWrap {p : ∀ i, Both (width c i) × Nat} (h : Control s c)
    (w : ModeOK s (width c) mode) (b : Builds s z)
    (v : Builds s (fun i => indexCode (p i))) (a : Builds s f) :
    Builds s (fun i => wrapR (mode i) (z i) (p i) (f i)) := by
  have n := controlWidth h
  have k : Num s (fun i => (p i).2) := v.right
  have x : Pixel s (d := width c) (fun i => (p i).1.1) := v.left.left
  have y : Pixel s (d := width c) (fun i => (p i).1.2) := v.left.right
  exact bApp (bApp (bApp b (bToken n k w x)) (bToken n k w y)) (bBind A a)

theorem bWalk {marks : ∀ i, List (Both (width c i))} {exit : I → Raw}
    (h : Control s c) (k : Num s k') (l : Builds s f) (r : Builds s g)
    (w : ModeOK s (width c) mode) (a : Act) (b : Builds s z) (e : Builds s exit)
    (p : Pairs s (width c) marks) :
    Builds s (fun i => walkR (arena (c i)) (palette (c i)) (mode i) a (k' i)
      (f i) (g i) (z i) (exit i) (marks i) (fun _ => identityR)) := by
  let out := fun i => app (exit i) (joinR (arena (c i)) (palette (c i)) (mode i) a
      (k' i + (marks i).length) (f i) (g i) (savesR (fun _ => identityR) ((marks i).zipIdx (k' i))))
  have numbered := bIndexed p k
  have base : Builds s out := bApp e
    (bJoin h (k.add p.length) l r w a
      (u := fun i => savesR (fun _ => identityR) ((marks i).zipIdx (k' i))) (bSaved numbered))
  apply numbered.foldr (B := fun _ => Raw) (fun _ => id) out
    (fun i => wrapR (mode i) (z i)) base
  let read := foldInput s (fun i (p : Both (width c i) × Nat) => indexCode p)
    (fun _ => @id Raw)
  have src := Builds.input read
  let j := fun u : Σ i, Raw × (Both (width c i) × Nat) => u.1
  exact bWrap (c := fun u => c (j u)) (p := fun u => u.2.2)
    (h.along j src.left) (w.pull j src.left) (b.along j src.left) src.right.right src.right.left

end Matching.Adversary.Run.Print

/-! A controller and two initial slots determine a complete call. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}
variable {x y : Channel (width c)} {u' : ∀ i, Both (width c i) → Raw}
open Colours (Hue)
variable {z : I → Raw} {mode : Modes (width c)}

theorem bHalt (h : Control s c) (k : Num s k') (w : ModeOK s (width c) mode) :
    Builds s (fun i => haltR (arena (c i)) (mode i) (k' i)) :=
  bLam (bBox (controlWidth h)) (bBind Obs
    (bApp (bName k.succ) (bDone h k.succ.succ (bName k) w)))

theorem bAction (h : Control s c) (k : Num s k') (w : ModeOK s (width c) mode)
    (p : Pixel s x) (a : Act) :
    Builds s (fun i => actionR (arena (c i)) (palette (c i)) (mode i) (x i) a (k' i)) := by
  have n := controlWidth h
  have b := bBox n
  have children : Builds s (fun i => ty (Child (Box (width c i)))) :=
    b.node (b.node (Builds.const _ (ty Out)))
  have marks : Pairs s (width c) (fun i => (x i,x i) :: (palette (c i)).pairs) :=
    Series.cons (bPair p p) (bPairs n)
  exact bLam b (bLam b (bLam children (bBind Obs
    (bWalk h k.succ.succ.succ.succ (bName k) (bName k.succ) w a
      (bName k.succ.succ) (bName k.succ.succ.succ) marks))))

def callR (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d))
    (g r : Fin d) (z : Raw) (k : Nat) :=
  app (app (app (app (app z (tokenR w r k)) (haltR B w k))
    (actionR B P w g (.put true) k)) (actionR B P w g (.put false) k)) (actionR B P w g .get k)

theorem raw_call (B : Board (Fin d)) (P : Palette (Fin d))
    (r : Arena.Row (Fin d) 1) (x : Var Γ (Unknown d)) (e : Names Γ) :
    raw (call B P r (.var x)) e k =
      callR B P r.mode (r.slots none) (r.slots (some 0)) (e x) k := by
  simp only [call,raw,raw_token,raw_halt,raw_action]
  rfl

theorem bCall (h : Control s c) (k : Num s k') (w : ModeOK s (width c) mode)
    (p : Pixel s x) (q : Pixel s y) (b : Builds s z) :
    Builds s (fun i => callR (arena (c i)) (palette (c i)) (mode i) (x i) (y i) (z i)
      (k' i)) :=
  bApp (bApp (bApp (bApp (bApp b (bToken (controlWidth h) k w q)) (bHalt h k w))
    (bAction h k w p (.put true))) (bAction h k w p (.put false))) (bAction h k w p .get)

end Matching.Adversary.Run.Print

/-! Pair the two terms of one test so both sides use the same traversal. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}
variable {x y : Channel (width c)} {u' : ∀ i, Both (width c i) → Raw}
open Colours (Hue)
variable {z : I → Raw} {mode : Modes (width c)}
open Probe.Level (one two)
abbrev RowOf (c : Controller) := Arena.Row (Slot c.size) 1
abbrev CaseOf (c : Controller) := Trial (Slot c.size)
abbrev Rows (c : I → Controller) := ∀ i, RowOf (c i)
variable {r : Rows c}

def testR (c : Controller) (j : CaseOf c) :=
  node (raw (leftTest (arena c) (palette c) j) (env 0) 1)
    (closed (rightTest j) 0)

def answerR (n : Nat) :=
  lam A (app (name 2) (app (name 3) (closed (numeral n) 4)))

theorem testR_eq (c : Controller) (r : RowOf c) (x y : Level) :
    testR c ⟨r,x,y⟩ =
      node (app (lam (Unknown (c.size+9)) (lam EndObs
        (app (callR (arena c) (palette c) r.mode (r.slots none) (r.slots (some 0))
          (name 1) 3) (answerR x.num)))) (name 0)) (closed (expected y.num) 0) := by
  unfold testR leftTest
  rw [raw,raw_closed]
  unfold closed testBody
  rw [raw,raw,raw,raw,raw_call]
  cases x <;> rfl

structure RowOK (s : I → Raw) (c : I → Controller) (r : Rows c) : Prop where
  mode : ModeOK s (width c) (fun i => (r i).mode)
  ghost : Pixel s (d := width c) (fun i => (r i).slots none)
  start : Pixel s (d := width c) (fun i => (r i).slots (some 0))

theorem bTest (h : Control s c) (v : RowOK s c r) (x y : Level) :
    Builds s (fun i => testR (c i) ⟨r i,x,y⟩) := by
  have q := bCall h (Num.fixed s 3) v.mode v.ghost v.start (Builds.const _ (name 1))
  have t := bApp (bLam (bUnknown (controlWidth h))
    (bBind EndObs (bApp q (Builds.const _ (answerR x.num))))) (Builds.const _ (name 0))
  exact (t.node (Builds.const _ (closed (expected y.num) 0))).congr
    (fun i => (testR_eq (c i) (r i) x y).symm)

def doublet {c : Controller} (r : RowOf c) : List (CaseOf c) := [⟨r,one,one⟩,⟨r,two,two⟩]

abbrev Suite (s : I → Raw) (c : I → Controller) (l : ∀ i, List (CaseOf (c i))) :=
  Series s (fun i => testR (c i)) l

theorem bDoublet (h : Control s c) (v : RowOK s c r) :
    Suite s c (fun i => doublet (r i)) :=
  (bTest h v one one).node ((bTest h v two two).node (Builds.const _ nil))

end Matching.Adversary.Run.Print

/-! Compute the whole ordered list, including the colour profiles. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}
variable {x y : Channel (width c)} {u' : ∀ i, Both (width c i) → Raw}
open Colours (Hue)
variable {z : I → Raw} {mode : Modes (width c)}
open Probe.Level (one two)
variable {r : Rows c}

def acceptedR (c : Controller) : List (CaseOf c) :=
  (acceptRows (arena c) (palette c)).flatMap doublet

def guardedR (c : Controller) : List (CaseOf c) :=
  (guardRows (palette c)).map (fun r => ⟨r,one,one⟩)

abbrev colorEnv (s : I → Raw) (c : I → Controller) :=
  mapInput s (fun i (j : Both (width c i)) => pairCode j)

theorem bMixed (h : Control s c) :
    Suite s c (fun i => ((profiles (palette (c i))).map mix).flatMap doublet) := by
  simp only [profiles,List.map_map,List.flatMap_map]
  apply (bPairs (controlWidth h)).flatMap
  have src := Builds.input (colorEnv s c)
  let j := fun t : Σ i, Both (width c i) => t.1
  exact bDoublet (c := fun t => c (j t))
    (r := fun t => mix (Arena.begin t.2.1 t.2.2))
    (h.along j src.left) ⟨.mix,src.right.left,src.right.right⟩

theorem bGrouped (h : Control s c) (p : Pixel s x) :
    Suite s c (fun i => ((profiles (palette (c i))).map (group (x i))).map
      (fun r => ⟨r,one,one⟩)) := by
  simp only [profiles,List.map_map]
  apply (bPairs (controlWidth h)).map
  have src := Builds.input (colorEnv s c)
  let j := fun t : Σ i, Both (width c i) => t.1
  exact bTest (c := fun t => c (j t))
    (r := fun t => group (x (j t)) (Arena.begin t.2.1 t.2.2)) (h.along j src.left)
    ⟨.group (p.pull j src.left),src.right.left,src.right.right⟩ one one

theorem bAccepted (h : Control s c) : Suite s c (fun i => acceptedR (c i)) := by
  have g := ghostPixel h
  have hi' := bDoublet h (r := fun i => hi (arena (c i))) ⟨.high,g,g⟩
  have lo' := bDoublet h (r := fun i => lo (arena (c i))) ⟨.low,g,g⟩
  have game' := fun b => bDoublet h (r := fun i => game b (Arena.Code.start (arena (c i)) b))
    ⟨.game b,g,initPixel h b⟩
  exact hi'.append (lo'.append ((game' false).append ((game' true).append (bMixed h))))

theorem bOneGroup (h : Control s c) (p : Pixel s x) :
    Suite s c (fun i => ⟨same (x i),one,one⟩ ::
      ((profiles (palette (c i))).map (group (x i))).map (fun r => ⟨r,one,one⟩)) :=
  (bTest h (r := fun i => same (x i)) ⟨.same p,p,p⟩ one one).node (bGrouped h p)

theorem bGuarded (h : Control s c) : Suite s c (fun i => guardedR (c i)) := by
  simp only [guardedR,guardRows,List.map_flatMap,List.map_cons]
  apply (controlWidth h).finRange.flatMap
  have src := Builds.input (lookupEnv s (width c))
  let j := fun t : Σ i, Fin (width c i) => t.1
  have a : Control (lookupEnv s (width c)) (fun t => c (j t)) := h.along j src.left
  have p : Pixel (lookupEnv s (width c)) (d := fun t => width c (j t)) (fun t => t.2) :=
    src.right
  exact bOneGroup (c := fun t => c (j t)) (x := fun t => t.2) a p

theorem bTrials (h : Control s c) :
    Suite s c (fun i => trials (arena (c i)) (palette (c i))) := by
  have g := ghostPixel h
  have b := bTest h (r := fun i => Paths.kill (arena (c i))) ⟨.kill,g,g⟩ two one
  exact b.node ((bAccepted h).append (bGuarded h))

end Matching.Adversary.Run.Print

/-! One finite program prints exactly the serialized matching instance
for each finite controller, including types and both sides of the equation. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}
variable {x y : Channel (width c)} {u' : ∀ i, Both (width c i) → Raw}
open Colours (Hue)
variable {z : I → Raw} {mode : Modes (width c)}
open Probe.Level (one two)
variable {r : Rows c}

def packR (k : Nat) (x y : Raw) :=
  app (app (closed (consOp (a := Target)) k) x) y

def emptyR (k : Nat) := lam (Target ⇒ Ans ⇒ Ans) (lam Ans (name (k+1)))

theorem raw_bundle (f : X → Tm Γ Target) (l : List X) (e : Names Γ) :
    raw (bundle f l) e k = l.foldr (fun j v => packR k (raw (f j) e k) v) (emptyR k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (packR k (raw (f i) e k)) ih

theorem bPack (k : Nat) (a : Builds s f) (b : Builds s g) :
    Builds s (fun i => packR k (f i) (g i)) :=
  bApp (bApp (Builds.const _ _) a) b

abbrev testEnv (s : I → Raw) (c : I → Controller) :=
  foldInput s (fun i => testR (c i)) (fun _ => @id Raw)

theorem bLeft {l : ∀ i, List (CaseOf (c i))} (v : Suite s c l) :
    Builds s (fun i => raw (bundle (leftTest (arena (c i)) (palette (c i))) (l i)) (env 0) 1) := by
  have src := Builds.input (testEnv s c)
  have q := v.foldr (B := fun _ => Raw) (fun _ => id) (fun _ => emptyR 1)
    (fun i j a => packR 1 (raw (leftTest (arena (c i)) (palette (c i)) j) (env 0) 1) a)
    (Builds.const _ _) (bPack 1 src.right.right.left src.right.left)
  exact q.congr (fun _ => (raw_bundle _ _ _).symm)

theorem bRight {l : ∀ i, List (CaseOf (c i))} (v : Suite s c l) :
    Builds s (fun i => closed (bundle rightTest (l i)) 0) := by
  have src := Builds.input (testEnv s c)
  have q := v.foldr (B := fun _ => Raw) (fun _ => id) (fun _ => emptyR 0)
    (fun _ j a => packR 0 (closed (rightTest j) 0) a)
    (Builds.const _ _) (bPack 0 src.right.right.right src.right.left)
  exact q.congr (fun _ => (raw_bundle _ _ _).symm)

theorem bInstance (h : Control s c) :
    Builds s (fun i => encode (instanceOf (c i).machine)) := by
  have names := (bUnknown (controlWidth h)).node (Builds.const _ nil)
  have suite := bTrials h
  exact names.node ((Builds.const _ (ty (Bundle Target))).node
    ((bLeft suite).node (bRight suite)))

theorem printer : ∃ p : Prog, ∀ c : Controller,
    Maps p (controllerCode c) (encode (instanceOf c.machine)) :=
  bInstance (c := id) (Builds.input controllerCode)

end Matching.Adversary.Run.Print
