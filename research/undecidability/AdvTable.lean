import AdvQuote
import AdvLoad

/-! # Programs that print the transition tables -/

/-! Access to the finite table, the colour slots and the queue cursor.
The two finite case analyses below work for arbitrary output trees. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}

abbrev Control (s : I → Raw) (c : I → Controller) :=
  Builds s (fun i => controllerCode (c i))
abbrev width (c : I → Controller) (i : I) := (c i).size + 9
abbrev arena (c : Controller) := board c.machine
abbrev palette (c : Controller) := canonical (c.size + 6)

theorem controlSize (h : Control s c) : Num s (fun i => (c i).size) := h.left

theorem controlWidth (h : Control s c) : Num s (width c) :=
  (controlSize h).add (Num.fixed s 9)

theorem ghostPixel (h : Control s c) :
    Pixel s (d := width c) (fun i => (arena (c i)).ghost) :=
  (controlSize h).add (Num.fixed s 8)

theorem initPixel (h : Control s c) (b : Bool) :
    Pixel s (d := width c) (fun i => ((arena (c i)).game b).initial) := by
  cases b
  · exact Num.fixed _ 1
  · exact h.right.left

theorem bEntry {x : ∀ i, Fin (c i).size} (h : Control s c)
    (p : Num s (fun i => (x i).val)) :
    Builds s (fun i => entry (c i) (x i)) := by
  have t : Series s (fun i => entry (c i)) (fun i => List.finRange (c i).size) := h.right.right
  exact t.select x p

def dataIndex (c : Controller) (n : Nat) : Fin c.size :=
  if h : n < c.size then ⟨n,h⟩ else c.machine.start

theorem bDataIndex (h : Control s c) (p : Num s k') :
    Num s (fun i => (dataIndex (c i) (k' i)).val) := by
  have q : Num s (fun i => (c i).machine.start.val) := h.right.left
  refine (Num.cond (p.lt (controlSize h)) p q).congr ?_
  intro i
  by_cases l : k' i < (c i).size <;> simp [l,dataIndex]

theorem bCursor (p : Num s k') (f : I → Queue.Cursor → Raw)
    (a : ∀ v, Builds s (fun i => f i v)) :
    Builds s (fun i => f i (Queue.decodeCursor (k' i))) := by
  have test := fun n => p.eq (Num.fixed _ n)
  refine ((test 1).cond (a (some (false,false)))
    ((test 2).cond (a (some (false,true)))
    ((test 3).cond (a (some (true,false)))
    ((test 4).cond (a (some (true,true))) (a none))))).congr ?_
  intro i
  match k' i with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | n+5 => rfl

open Colours (Hue)

theorem bHue {x : Channel (width c)} (h : Control s c) (p : Pixel s x)
    (f : I → Option Hue → Raw) (a : ∀ v, Builds s (fun i => f i v)) :
    Builds s (fun i => f i (decodeHue (x i))) := by
  have test := fun n => p.eq ((controlSize h).add (Num.fixed _ n))
  refine ((test 5).cond (a (some 0)) ((test 6).cond (a (some 1))
    ((test 7).cond (a (some 2)) (a none)))).congr ?_
  intro i
  simp only [decodeHue,decide_eq_true_eq]
  by_cases a : (x i).val = (c i).size + 5 <;>
    by_cases b : (x i).val = (c i).size + 6 <;>
    by_cases g : (x i).val = (c i).size + 7 <;> simp [a,b,g]

theorem bAccept {x : Channel (width c)} (h : Control s c) (p : Pixel s x)
    (b : Bool) : Bit s (fun i => ((arena (c i)).game b).accept (x i)) := by
  have test := p.lt ((controlSize h).add (Num.fixed _ 5))
  cases b
  · have q := bCursor p (fun _ v => truth (Queue.stamp.ok v))
      (fun _ => Builds.const _ _)
    refine (test.cond q (Bit.fixed _ false)).congr ?_
    intro i
    by_cases e : (x i).val < (c i).size + 5 <;>
      simp [arena,board,queueGame,decodeState,e,Queue.fifoRep]
  · have q := bEntry h (x := fun i => dataIndex (c i) (x i).val) (bDataIndex h p)
    refine (test.cond q.left (Bit.fixed _ false)).congr ?_
    intro i
    by_cases e : (x i).val < (c i).size + 5 <;>
      simp [arena,board,queueGame,decodeState,e,Queue.dataRep,Queue.dataGame,dataIndex]

end Matching.Adversary.Run.Print

/-! Compute a game cell on any pair of slots. An invalid lookup gives
the unit numeral. A valid one calls the stored answers in branch order. -/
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

def cellR (k : Nat) (z : Raw) (u : Both d → Raw) : Option (Bool → Both d) → Raw
  | none => unitR k
  | some f => app (u (f true)) (app (u (f false)) z)

theorem use_cell (l r z : Raw) (u : Both d → Raw) (p : Option (Bool → Both d)) :
    use (opsR k l r u) z (cell p) = cellR k z u p := by cases p <;> rfl

theorem bSome {z : I → Raw} (k : I → Nat) (p : ∀ i, Bool → Both (width c i))
    (b : Builds s z) (t : Table s (width c) u')
    (e : ∀ v, Builds s (fun i => pairCode (p i v))) :
    Builds s (fun i => cellR (k i) (z i) (u' i) (some (p i))) :=
  bApp (t id (Builds.input _) (fun i => p i true) (e true))
    (bApp (t id (Builds.input _) (fun i => p i false) (e false)) b)

def getR (m k : Nat) (z : Raw) (u : Both (m+9) → Raw) (f : Hue → Slot m) :
    Option Hue → Raw
  | none => unitR k
  | some a => cellR k z u (some (fun _ => (ghostSlot m,f a)))

theorem bGet {z : I → Raw} (h : Control s c) (k : Num s k') (b : Builds s z)
    (t : Table s (width c) u') (p : Pixel s y) (f : ∀ i, Hue → Slot (c i).size)
    (q : ∀ a, Num s (fun i => (f i a).val)) :
    Builds s (fun i => getR (c i).size (k' i) (z i) (u' i) (f i) (decodeHue (y i))) := by
  apply bHue h p (fun i => getR (c i).size (k' i) (z i) (u' i) (f i))
  intro v
  cases v with
  | none => exact bUnit k
  | some a =>
    exact bSome k' (fun i _ => (ghostSlot (c i).size,f i a)) b t
      (fun _ => (ghostPixel h).node (q a))

def stepR {α : Type} {m : Nat} (r : Queue.Representation α (m+5)) (g : Queue.Game α)
    (j : α) (a : Act) (y : Slot m) (k : Nat) (z : Raw) (u : Both (m+9) → Raw) : Raw :=
  match a with
  | .put b => cellR k z u (some (fun v =>
      (hueCode m (g.put j b v).1,stateCode r (g.put j b v).2)))
  | .get => getR m k z u (fun v => stateCode r (g.get j v)) (decodeHue y)

theorem stepR_if {α : Type} {m : Nat} (r : Queue.Representation α (m+5)) (g : Queue.Game α)
    {x' : Slot m} (j : α) (hj : ∀ h : x'.val < m+5, r.unpack ⟨x'.val,h⟩ = j)
    (a : Act) (y : Slot m) (k : Nat) (z : Raw) (u : Both (m+9) → Raw) :
    cellR k z u ((queueGame r g).next a x' y) =
      if x'.val < m+5 then stepR r g j a y k z u else unitR k := by
  by_cases e : x'.val < m+5
  · cases a with
    | put b => simp [queueGame,decodeState,e,hj,stepR]
    | get =>
      simp only [queueGame,decodeState,e,↓reduceDIte,hj,↓reduceIte,stepR]
      cases decodeHue y <;> rfl
  · cases a <;> simp [queueGame,decodeState,e,cellR]

end Matching.Adversary.Run.Print

/-! The two game tables in the matching instance. The first has a
fixed finite cursor. The second uses the supplied controller table. -/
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
variable {z : I → Raw}

theorem bStamp (h : Control s c) (k : Num s k') (b : Builds s z)
    (t : Table s (width c) u') (p : Pixel s y) (a : Act) (v : Queue.Cursor) :
    Builds s (fun i => stepR (Queue.fifoRep (c i).size) Queue.stamp v a
      (y i) (k' i) (z i) (u' i)) := by
  cases a with
  | put l =>
    let out := fun d => Queue.stamp.put v l d
    apply bSome k' (fun i d => (hueCode (c i).size (out d).1,
      stateCode (Queue.fifoRep (c i).size) (out d).2)) b t
    intro d
    exact (((controlSize h).add (Num.fixed _ 5)).add (Num.fixed _ (out d).1.val)).node
      (Num.fixed _ (Queue.index (out d).2).val)
  | get =>
    exact bGet h k b t p
      (fun i a => stateCode (Queue.fifoRep (c i).size) (Queue.stamp.get v a))
      (fun a => Num.fixed _ (Queue.index (Queue.stamp.get v a)).val)

theorem bData (h : Control s c) (k : Num s k') (b : Builds s z)
    (t : Table s (width c) u') (p : Pixel s y) (a : Act)
    (j : ∀ i, Fin (c i).size) (q : Num s (fun i => (j i).val)) :
    Builds s (fun i => stepR (Queue.dataRep (c i).machine) (Queue.dataGame (c i).machine)
      (j i) a (y i) (k' i) (z i) (u' i)) := by
  have tape := bEntry h (x := j) q
  cases a with
  | put l =>
    apply bSome k' (fun i _ => (hueCode (c i).size (Queue.mark false l),
      stateCode (Queue.dataRep (c i).machine) ((c i).machine.put (j i) l))) b t
    intro _
    apply Builds.node (((controlSize h).add (Num.fixed _ 5)).add
      (Num.fixed _ (Queue.mark false l).val))
    cases l
    · exact tape.right.left
    · exact tape.right.right.left
  | get =>
    apply bGet h k b t p (fun i a => stateCode (Queue.dataRep (c i).machine)
      ((c i).machine.get (j i) (Queue.rightBit a)))
    intro a
    cases Queue.rightBit a
    · exact tape.right.right.right.left
    · exact tape.right.right.right.right

theorem bCell (h : Control s c) (k : Num s k') (b : Builds s z)
    (t : Table s (width c) u') (p : Pixel s x) (q : Pixel s y) (a : Act) (v : Bool) :
    Builds s (fun i => cellR (k' i) (z i) (u' i)
      (((arena (c i)).game v).next a (x i) (y i))) := by
  have test := p.lt ((controlSize h).add (Num.fixed _ 5))
  cases v
  · have r := bCursor p (fun i j => stepR (Queue.fifoRep (c i).size) Queue.stamp j a
        (y i) (k' i) (z i) (u' i)) (bStamp h k b t q a)
    refine (test.cond r (bUnit k)).congr ?_
    intro i
    simp only [decide_eq_true_eq]
    exact (stepR_if (Queue.fifoRep (c i).size) Queue.stamp (x' := x i)
      (Queue.decodeCursor (x i).val) (fun _ => rfl) a (y i) (k' i) (z i) (u' i)).symm
  · have r := bData h k b t q a (fun i => dataIndex (c i) (x i).val) (bDataIndex h p)
    refine (test.cond r (bUnit k)).congr ?_
    intro i
    simp only [decide_eq_true_eq]
    exact (stepR_if (Queue.dataRep (c i).machine) (Queue.dataGame (c i).machine)
      (x' := x i) (dataIndex (c i) (x i).val) (fun _ => rfl) a (y i) (k' i) (z i) (u' i)).symm

end Matching.Adversary.Run.Print

/-! Two folds over the child table and two tests on an input vector. -/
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

theorem tablePull (t : Table s (width c) u') {e : J → Raw} (r : J → I)
    (h : Builds e (fun j => s (r j))) :
    Table e (width (fun j => c (r j))) (fun j => u' (r j)) := by
  intro K w a p x z
  exact t (fun j => r (a j)) (h.along a p) x z

theorem bSupply {q : ∀ i, Fin (d' i) → Raw} (n : Num s d') (p : Builds s f)
    (a : ∀ {J : Type} {r : J → Raw} (x : J → I), Builds r (fun j => s (x j)) →
      ∀ y : Channel (fun j => d' (x j)), Pixel r y → Builds r (fun j => q (x j) (y j))) :
    Builds s (fun i => feed (f i) (q i)) := by
  have src := Builds.input (lookupEnv s d')
  exact bFeed n p (a (fun j : Σ i, Fin (d' i) => j.1) src.left (fun j => j.2) src.right)

def outsideR (k : Nat) (l : Raw) (x : Fin d) :=
  feed l (fun y => if y = x then unitR k else closed (numeral 2) k)

def bothR (k : Nat) (l : Raw) (x : Fin d) :=
  feed l (fun y => if y = x then outsideR k l x else unitR k)

theorem bOutside {x : Channel d'} (n : Num s d') (k : Num s k') (l : Builds s f)
    (p : Pixel s x) :
    Builds s (fun i => outsideR (k' i) (f i) (x i)) := by
  unfold outsideR
  apply bSupply n l
  intro J r a h y v
  have j := k.pull a h
  exact ((pixel_eq v (p.pull a h)).cond (bUnit j) (bClosed (numeral 2) j)).congr
    (fun _ => by simp)

theorem bBoth {x : Channel d'} (n : Num s d') (k : Num s k') (l : Builds s f)
    (p : Pixel s x) :
    Builds s (fun i => bothR (k' i) (f i) (x i)) := by
  unfold bothR
  apply bSupply n l
  intro J r a h y v
  exact ((pixel_eq v (p.pull a h)).cond ((bOutside n k l p).along a h)
    (bUnit (k.pull a h))).congr (fun _ => by simp)

theorem use_outside (l r z : Raw) (u : Both d → Raw) (x : Fin d)
    (b : (Fin d → Recipe (Fin d)) → Recipe (Fin d)) (v : Raw)
    (h : ∀ p, use (opsR k l r u) z (b p) =
      feed v (fun i => use (opsR k l r u) z (p i))) :
    use (opsR k l r u) z (outside b x) = outsideR k v x := by
  rw [outside,h]
  apply congrArg (feed v (d := d))
  funext i
  by_cases e : i = x <;> simp [e] <;> rfl

theorem use_both (l r z : Raw) (u : Both d → Raw) (x : Fin d)
    (b : (Fin d → Recipe (Fin d)) → Recipe (Fin d)) (v : Raw)
    (h : ∀ p, use (opsR k l r u) z (b p) =
      feed v (fun i => use (opsR k l r u) z (p i))) :
    use (opsR k l r u) z (both b x) = bothR k v x := by
  rw [both,h]
  apply congrArg (feed v (d := d))
  funext i
  by_cases e : i = x
  · simp only [e,↓reduceIte]
    exact use_outside _ _ _ _ _ _ _ h
  · simp [e]
    rfl

theorem use_chain (l r z : Raw) (u : Both d → Raw) (p : List (Both d)) :
    use (opsR k l r u) z (chain .seed p) = p.foldr (fun i v => app (u i) v) z := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg (app (u i)) ih

theorem use_all (l r z : Raw) (u : Both d → Raw) (p : List (Both d)) :
    use (opsR k l r u) z (Arena.Code.all p) =
      p.foldr (fun i v => multR k (app (u i) z) v) (unitR k) := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg (multR k (app (u i) z)) ih

end Matching.Adversary.Run.Print

/-! Both types of recipe are computed from the finite board. -/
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

def scanPairs (s : I → Raw) (d : I → Nat) :=
  foldInput s (fun i (j : Both (d i)) => pairCode j) (fun _ => @id Raw)

theorem bChain (h : Control s c) (b : Builds s z) (t : Table s (width c) u') :
    Builds s (fun i =>
      (palette (c i)).pairs.foldr (fun j v => app (u' i j) v) (z i)) := by
  have src := Builds.input (scanPairs s (width c))
  let r := fun j : Σ i, Raw × Both (width c i) => j.1
  exact (bPairs (controlWidth h)).foldr (B := fun _ => Raw) (fun _ => id) z
    (fun i j v => app (u' i j) v) b
    (bApp (t r src.left (fun j => j.2.2) src.right.right) src.right.left)

theorem bAll (h : Control s c) (k : Num s k') (b : Builds s z) (t : Table s (width c) u') :
    Builds s (fun i => (palette (c i)).pairs.foldr
      (fun j v => multR (k' i) (app (u' i j) (z i)) v) (unitR (k' i))) := by
  have src := Builds.input (scanPairs s (width c))
  let r := fun j : Σ i, Raw × Both (width c i) => j.1
  have q := t r src.left (fun j => j.2.2) src.right.right
  exact (bPairs (controlWidth h)).foldr (B := fun _ => Raw) (fun _ => id)
    (fun i => unitR (k' i))
    (fun i j v => multR (k' i) (app (u' i j) (z i)) v) (bUnit k)
    (bMult (k.pull r src.left) (bApp q (b.along r src.left)) src.right.left)

theorem bFinish (h : Control s c) (k : Num s k') (l : Builds s f)
    (b : Builds s z) (w : ModeOK s (width c) mode) (r : I → Raw)
    (u : ∀ i, Both (width c i) → Raw) :
    Builds s (fun i => use (opsR (k' i) (f i) (r i) (u i)) (z i)
      (Arena.Code.finish (arena (c i)) (mode i))) := by
  have n := controlWidth h
  cases w with
  | high | low => exact b
  | kill => exact bUnit k
  | mix =>
    exact bSupply n l (q := fun i _ => z i) (fun a v _ _ => b.along a v)
  | same p =>
    refine (bMult k b (bOutside n k l p)).congr ?_
    intro i
    exact congrArg (multR (k' i) (z i))
      (use_outside _ _ _ _ _ .left (f i) (fun _ => rfl)).symm
  | group p =>
    refine (bMult k b (bBoth n k l p)).congr ?_
    intro i
    exact congrArg (multR (k' i) (z i))
      (use_both _ _ _ _ _ .left (f i) (fun _ => rfl)).symm
  | game v =>
    let test := fun i y => ((arena (c i)).game v).accept y
    refine bSupply n l (q := fun i j => use (opsR (k' i) (f i) (r i) (u i)) (z i)
      (if test i j then .seed else .unit)) ?_
    intro J e a env j p
    have q := bAccept (c := fun t => c (a t)) (h.along a env) p v
    refine (q.cond (b.along a env) (bUnit (k.pull a env))).congr ?_
    intro i
    dsimp only [test]
    split <;> rfl

end Matching.Adversary.Run.Print

/-! A visit may read a pair of slots, recurse through all child answers
or compare two outside tests. This covers every row of the printer. -/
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

theorem bGrid (h : Control s c) (k : Num s k') (l : Builds s f) (r : Builds s g)
    (b : Builds s z) (t : Table s (width c) u') (a : Act) (v : Bool) :
    Builds s (fun i => feed (f i) (fun x => feed (g i) (fun y =>
      cellR (k' i) (z i) (u' i) (((arena (c i)).game v).next a x y)))) := by
  apply bSupply (controlWidth h) l
  intro J e j env x p
  apply bSupply ((controlWidth h).pull j env) (r.along j env)
  intro K d₁ q src y w
  let base := fun i => j (q i)
  have get := env.along q src
  exact bCell (c := fun i => c (base i)) (h.along base get) (k.pull base get)
    (b.along base get) (tablePull t base get) (p.pull q src) w a v

theorem bVisit (h : Control s c) (k : Num s k') (l : Builds s f) (r : Builds s g)
    (b : Builds s z) (t : Table s (width c) u') (a : Act) (w : ModeOK s (width c) mode) :
    Builds s (fun i => use (opsR (k' i) (f i) (g i) (u' i)) (z i)
      (visit (arena (c i)) (palette (c i)) a (mode i))) := by
  have n := controlWidth h
  have ghost := bApp (t id (Builds.input _) (fun i =>
    ((arena (c i)).ghost,(arena (c i)).ghost))
    (bPair (ghostPixel h) (ghostPixel h))) b
  cases w with
  | high | low | kill => exact ghost
  | mix =>
    let z' := fun i => (palette (c i)).pairs.foldr (fun j v => app (u' i j) v) (z i)
    have inner := bSupply n r (q := fun i _ => z' i)
      (fun j src _ _ => (bChain h b t).along j src)
    refine (bSupply n l (q := fun i _ => feed (d := width c i) (g i) (fun _ => z' i))
      (fun j src _ _ => inner.along j src)).congr ?_
    intro i
    simp only [visit,use,use_chain]
    rfl
  | @same x p =>
    have q := bApp (t id (Builds.input _) (fun i => (x i,x i)) (bPair p p)) b
    refine (bMult k (bMult k b (bMult k (bOutside n k l p) (bOutside n k r p))) q).congr ?_
    intro i
    simp only [visit,use]
    rw [use_outside _ _ _ _ _ .left (f i) (fun _ => rfl),
        use_outside _ _ _ _ _ .right (g i) (fun _ => rfl)]
    rfl
  | group p =>
    refine (bMult k (bMult k b (bMult k (bBoth n k l p) (bBoth n k r p)))
      (bAll h k b t)).congr ?_
    intro i
    simp only [visit,use,use_all]
    rw [use_both _ _ _ _ _ .left (f i) (fun _ => rfl),
        use_both _ _ _ _ _ .right (g i) (fun _ => rfl)]
    rfl
  | game v =>
    refine (bGrid h k l r b t a v).congr ?_
    intro i
    simp only [visit,use,use_cell]
    rfl

end Matching.Adversary.Run.Print
