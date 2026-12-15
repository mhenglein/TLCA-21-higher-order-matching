import AdvCompute
import AdvCode

/-! # Encoding the types and terms of the matching equation -/

/-! A fully explicit binary-tree code for Church-style matching problems.
Free variables occupy the first levels in the order of the unknown context.
A binder at depth k uses level k, so weakening preserves old names. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}

abbrev Raw := Run.Tree

def ty : Ty → Raw
  | .atom i => node nil (num i)
  | a ⇒ b => node (ty a) (ty b)

def name (k : Nat) : Raw := node nil (num k)
def rigid (a : Ty) (i : Nat) : Raw := node (num 1) (node (ty a) (num i))
def app (t u : Raw) : Raw := node (num 2) (node t u)
def lam (a : Ty) (t : Raw) : Raw := node (num 3) (node (ty a) t)

abbrev Names (Γ : Ctx) := ∀ {a}, Var Γ a → Raw

def add (v : Raw) (e : Names Γ) : Names (a :: Γ)
  | _, .vz => v
  | _, .vs i => e i

def env : {Γ : Ctx} → Nat → Names Γ
  | [], _, _, i => nomatch i
  | _ :: _, k, _, .vz => name k
  | _ :: _, k, _, .vs i => env (k+1) i

def raw : {Γ : Ctx} → {a : Ty} → Tm Γ a → Names Γ → Nat → Raw
  | _, _, .var j, e, _ => e j
  | _, t, .con i, _, _ => rigid t i
  | _, _, .app f x, e, k => app (raw f e k) (raw x e k)
  | _, _, @Tm.lam a _ _ t, e, k => lam a (raw t (add (name k) e) (k+1))

def closed (t : Tm [] a) (k : Nat) := raw t (env 0) k

def encode (p : Problem) :=
  node (cells ty p.unknowns) (node (ty p.result)
    (node (raw p.lhs (env 0) p.unknowns.length) (closed p.rhs 0)))

theorem raw_ren (t : Tm Γ a) (ρ : Ren Γ Δ) (e : Names Δ) (g : Names Γ)
    (h : ∀ {b} (i : Var Γ b), e (ρ i) = g i) (k : Nat) :
    raw (ren ρ t) e k = raw t g k := by
  induction t generalizing Δ k with
  | var i => exact h i
  | con => rfl
  | app _ _ l r => rw [ren,raw,l _ _ _ h,r _ _ _ h,raw]
  | lam _ ih =>
    rw [ren,raw,raw,ih]
    intro _ i
    cases i with
    | vz => rfl
    | vs i => exact h i

theorem raw_shift (t : Tm Γ a) (e : Names Γ) (v : Raw) (k : Nat) :
    raw (ren (shift (a := b)) t) (add v e) k = raw t e k :=
  raw_ren _ _ _ _ (fun _ => rfl) _

theorem raw_closed (t : Tm [] a) (e : Names Γ) (k : Nat) :
    raw (sub empty t) e k = closed t k := by
  let ρ : Ren [] Γ := fun i => nomatch i
  have h := raw_ren t ρ e (env 0) (fun i => nomatch i) k
  rw [← sub_id (ren ρ t),sub_ren,empty_unique (fun i => vars (ρ i)) empty] at h
  exact h

/-! Exact encoders for the types and the fixed subterms. -/
variable {f g t : I → Raw} {u v : I → Ty} {k' : I → Nat}

theorem bName (h : Num s k') : Builds s (fun i => name (k' i)) :=
  (Builds.const _ .nil).node h

theorem bApp (l : Builds s f) (r : Builds s g) :
    Builds s (fun i => app (f i) (g i)) :=
  (Builds.const _ _).node (l.node r)

theorem bLam (p : Builds s (fun i => ty (u i))) (q : Builds s f) :
    Builds s (fun i => lam (u i) (f i)) :=
  (Builds.const _ _).node (p.node q)

theorem bBind (a : Ty) (q : Builds s f) :
    Builds s (fun i => lam a (f i)) :=
  bLam (u := fun _ => a) (Builds.const _ _) q

theorem bFixed (t : Tm Γ a) (e : I → Names Γ) (n : Num s k')
    (v : ∀ {b} (j : Var Γ b), Builds s (fun i => e i j)) :
    Builds s (fun i => raw t (e i) (k' i)) := by
  induction t generalizing k' with
  | var j => exact v j
  | con => exact Builds.const _ _
  | app _ _ l r => exact bApp (l e n v) (r e n v)
  | lam _ ih =>
    apply bBind
    apply ih (fun i => add (name (k' i)) (e i)) n.succ
    intro _ j
    cases j with
    | vz => exact bName n
    | vs j => exact v j

theorem bClosed (t : Tm [] a) (n : Num s k') :
    Builds s (fun i => closed t (k' i)) :=
  bFixed t (fun _ => env 0) n (fun j => nomatch j)

theorem bArrow (l : Builds s (fun i => ty (u i))) (r : Builds s (fun i => ty (v i))) :
    Builds s (fun i => ty (u i ⇒ v i)) := l.node r

theorem bBox (h : Num s k') : Builds s (fun i => ty (Box (k' i))) := by
  apply h.recur (fun _ j => ty (Box j)) (Builds.const _ _)
  have v := Builds.input (recEnv s k' (fun _ j => ty (Box j)))
  exact (Builds.const _ (ty C)).node v.right.right

theorem bBoxRepeat (n : Num s k') (b : Builds s f) :
    Builds s (fun i => Nat.repeat (lam C) (k' i) (f i)) := by
  let v := fun i j => Nat.repeat (lam C) j (f i)
  apply n.recur v b
  have r := Builds.input (recEnv s k' v)
  exact bBind C r.right.right

/-! Quotation formulas for a variable number of Church binders.
Both currying and application enumerate the same finite indices. -/
def feed (v : Raw) (x : Fin d → Raw) : Raw :=
  (List.finRange d).foldl (fun h i => app h (x i)) v

def marks (k : Nat) (x : Fin d → Raw) (t : Raw) : Raw :=
  (List.finRange d).foldr (fun i r => app (app (closed (watchTm 3) k) (x i)) r) t

theorem raw_supply (v : Tm Γ (Box d)) (x : Inputs d Γ) (e : Names Γ) :
    raw (supply v x) e k = feed (raw v e k) (fun i => raw (x i) e k) := by
  unfold feed
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [supply,ih,List.finRange_succ,List.foldl_cons,List.foldl_map]
    rfl

theorem raw_marks (x : Inputs d Γ) (t : Tm Γ C) (e : Names Γ) :
    raw (marksTm x t) e k = marks k (fun i => raw (x i) e k) (raw t e k) := by
  unfold marks
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [marksTm,testTm,raw,ih,List.finRange_succ,List.foldr_cons,List.foldr_map]
    rfl

def params (d k : Nat) : Fin d → Raw := fun i => name (k + i.val)

theorem raw_pack (f : Arena.Code.Body d Γ) (e : Names Γ) (k : Nat)
    (v : Nat → (Fin d → Raw) → Raw)
    (h : ∀ {Δ} (ρ : Ren Γ Δ) (x : Inputs d Δ) (u : Names Δ) (j : Nat),
      (∀ {b} (i : Var Γ b), u (ρ i) = e i) →
      raw (f ρ x) u j = v j (fun i => raw (x i) u j)) :
    raw (pack f) e k = Nat.repeat (lam C) d (v (k+d) (params d k)) := by
  induction d generalizing Γ k with
  | zero =>
    apply (h (fun i => i) Fin.elim0 e k (fun i => rfl)).trans
    exact congrArg (v k) (funext fun i => i.elim0)
  | succ d ih =>
    let g : Arena.Code.Body d (C :: Γ) := fun ρ x =>
      f (fun i => ρ (.vs i)) (Fin.cases (.var (ρ .vz)) x)
    have q := ih g (add (name k) e) (k+1) (fun j ys => v j (Fin.cases (name k) ys)) (by
      intro Δ ρ x u j a
      apply (h (fun i => ρ (.vs i)) (Fin.cases (.var (ρ .vz)) x)
        u j (fun i => a (.vs i))).trans
      apply congrArg (v j)
      funext i
      cases i using Fin.cases with
      | zero => exact a .vz
      | succ => rfl)
    have p : Fin.cases (name k) (params d (k+1)) = params (d+1) k := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change name (k + 1 + i.val) = name (k + (i.val+1))
        exact congrArg name (by omega)
    rw [p,show k + 1 + d = k + (d+1) by omega] at q
    exact congrArg (lam C) q

def guardRaw (d k : Nat) (t : Raw) :=
  let z := params d k
  Nat.repeat (lam C) d (marks (k+d) z (app (closed cleanTm (k+d)) (feed t z)))

theorem raw_guard (t : Tm Γ (Box d)) (e : Names Γ) :
    raw (guardTm t) e k = guardRaw d k (raw t e (k+d)) := by
  apply raw_pack _ e k (fun j z => marks j z (app (closed cleanTm j) (feed (raw t e j) z)))
  intro Δ ρ x u j a
  rw [raw_marks,raw,raw_supply,raw_ren _ _ _ e a]
  rfl

end Matching.Adversary.Run.Print

/-! Supply and bind a computed number of arguments. A single
program for one computed index suffices for a whole vector. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}

abbrev lookupEnv (s : I → Raw) (d : I → Nat) :=
  mapInput s (fun i (j : Fin (d i)) => num j.val)

abbrev Vector (s : I → Raw) (d : I → Nat) (x : ∀ i, Fin (d i) → Raw) :=
  Builds (lookupEnv s d) (fun j => x j.1 j.2)

def scanEnv (s : I → Raw) (d : I → Nat) :=
  foldInput s (fun i (j : Fin (d i)) => num j.val) (fun _ => id)

theorem coord {x : ∀ i, Fin (d' i) → Raw} (l : Vector s d' x) :
    Builds (scanEnv s d') (fun j => x j.1 j.2.2) :=
  l.along (fun j : Σ i, Raw × Fin (d' i) => ⟨j.1,j.2.2⟩)
    ((Builds.input (scanEnv s d')).left.node (Builds.input (scanEnv s d')).right.right)

theorem bFeed {x : ∀ i, Fin (d' i) → Raw}
    (n : Num s d') (b : Builds s f) (a : Vector s d' x) :
    Builds s (fun i => feed (f i) (x i)) := by
  have src := Builds.input (scanEnv s d')
  exact n.finRange.foldl (B := fun _ => Raw) (fun _ => id) f
    (fun i h j => app h (x i j)) b (bApp src.right.left (coord a))

theorem bMarks {x : ∀ i, Fin (d' i) → Raw} (n : Num s d') (j : Num s k')
    (b : Builds s f) (a : Vector s d' x) :
    Builds s (fun i => marks (k' i) (x i) (f i)) := by
  have src := Builds.input (scanEnv s d')
  have k := j.along (fun m : Σ i, Raw × Fin (d' i) => m.1) src.left
  exact n.finRange.foldr (B := fun _ => Raw) (fun _ => id) f
    (fun i v r => app (app (closed (watchTm 3) (k' i)) (x i v)) r)
    b (bApp (bApp (bClosed (watchTm 3) k) (coord a)) src.right.left)

theorem bParams (d' : I → Nat) (k : Num s k') :
    Vector s d' (fun i => params (d' i) (k' i)) := by
  let e := lookupEnv s d'
  have atIndex : Num e (fun j => j.2.val) := (Builds.input e).right
  have first : Num e (fun j => k' j.1) := k.along (fun j : Σ i, Fin (d' i) => j.1) (Builds.input e).left
  exact bName (first.add atIndex)

theorem bGuard (n : Num s d') (k : Num s k') (b : Builds s f) :
    Builds s (fun i => guardRaw (d' i) (k' i) (f i)) := by
  have x := bParams d' k
  exact bBoxRepeat n (bMarks n (k.add n) (bApp (bClosed cleanTm (k.add n)) (bFeed n b x)) x)

/-! Each family of root tests fixes the mode tag but can carry a
computed coordinate. Such families persist under nested list folds. -/
abbrev Channel (d : I → Nat) := ∀ i, Fin (d i)
abbrev Pixel (s : I → Raw) {d : I → Nat} (x : Channel d) :=
  Num s (fun i => (x i).val)

abbrev Modes (d : I → Nat) := ∀ i, Mode (Fin (d i))

inductive ModeOK (s : I → Raw) (d : I → Nat) : Modes d → Prop where
  | high : ModeOK s d (fun _ => .high)
  | low : ModeOK s d (fun _ => .low)
  | kill : ModeOK s d (fun _ => .kill)
  | game (b : Bool) : ModeOK s d (fun _ => .game b)
  | mix : ModeOK s d (fun _ => .mix)
  | same {x : Channel d} (p : Pixel s x) : ModeOK s d (fun i => .same (x i))
  | group {x : Channel d} (p : Pixel s x) : ModeOK s d (fun i => .group (x i))

theorem ModeOK.pull {t : J → Raw} {w : Modes d'} (h : ModeOK s d' w)
    (r : J → I) (u : Builds t (fun j => s (r j))) :
    ModeOK t (fun j => d' (r j)) (fun j => w (r j)) := by
  cases h with
  | high => exact .high
  | low => exact .low
  | kill => exact .kill
  | mix => exact .mix
  | game b => exact .game b
  | same k => exact .same (k.pull r u)
  | group k => exact .group (k.pull r u)

theorem pixel_eq {a b : Channel d'} (x : Pixel s a) (y : Pixel s b) :
    Bit s (fun i => decide (a i = b i)) :=
  (x.eq y).congr fun i => congrArg truth (by simp [Fin.ext_iff])

theorem ModeOK.bit_ok {w : Modes d'} {a b : Channel d'} (h : ModeOK s d' w)
    (x : Pixel s a) (y : Pixel s b) :
    Bit s (fun i => Arena.Paths.bit (w i) (a i) (b i)) := by
  cases h with
  | high | kill => exact Bit.fixed _ true
  | low => exact Bit.fixed _ false
  | game _ | mix => exact pixel_eq y x
  | same k => exact pixel_eq y k
  | @group c k =>
    have u := pixel_eq x k
    have v := pixel_eq y k
    refine ((u.and v).or (u.neg.and v.neg)).congr ?_
    intro i
    by_cases l : a i = c i <;> by_cases r : b i = c i <;> simp [Arena.Paths.bit,l,r]

/-! Turn a mode and a colour into the code of a guarded register. -/
variable {w : Modes d'} {x y : Channel d'}

def unitR (k : Nat) := closed (numeral 1) k
def multR (k : Nat) (v u : Raw) := app (app (closed Powers.mult k) v) u

def payload (m : Mode (Fin d)) (i : Fin d) (k : Nat) (u : Fin d → Raw) :=
  (List.finRange d).foldr (fun j t =>
    multR k (if Arena.Paths.bit m i j then u j else unitR k) t) (unitR k)

def tokenR (m : Mode (Fin d)) (i : Fin d) (k : Nat) : Raw :=
  guardRaw d k (Nat.repeat (lam C) d (payload m i (k+d+d) (params d (k+d))))

theorem raw_fold (u : X → Tm Γ C) (l : List X) (e : Names Γ) :
    raw (Arena.Code.fold Powers.join (numeral 1) u l) e k =
      l.foldr (fun i t => multR k (raw (u i) e k) t) (unitR k) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Arena.Code.fold,Powers.join,raw,ih]
    rfl

theorem raw_token (m : Mode (Fin d)) (i : Fin d) (e : Names Γ) :
    raw (tokenTm m i) e k = tokenR m i k := by
  rw [tokenTm,raw_guard]
  apply congrArg (guardRaw d k)
  apply raw_pack _ e (k+d) (payload m i)
  intro Δ ρ z b j _
  rw [raw_fold]
  unfold payload
  congr 1
  funext v t
  by_cases h : Arena.Paths.bit m i v = true <;> simp [select,h] <;> rfl

theorem bUnit (k : Num s k') : Builds s (fun i => unitR (k' i)) :=
  bClosed (numeral 1) k

theorem bMult (k : Num s k') (l : Builds s f) (r : Builds s g) :
    Builds s (fun i => multR (k' i) (f i) (g i)) :=
  bApp (bApp (bClosed Powers.mult k) l) r

theorem bPayload {v : ∀ i, Fin (d' i) → Raw} (n : Num s d') (k : Num s k')
    (h : ModeOK s d' w) (a : Pixel s x) (p : Vector s d' v) :
    Builds s (fun i => payload (w i) (x i) (k' i) (v i)) := by
  let r := scanEnv s d'
  let base := fun j : Σ i, Raw × Fin (d' i) => j.1
  have z := Builds.input r
  have pos : Pixel r (d := fun j => d' j.1) (fun j => j.2.2) := z.right.right
  have check := (h.pull base z.left).bit_ok (a.pull base z.left) pos
  have time := k.pull base z.left
  have term := check.cond (coord p) (bUnit time)
  exact n.finRange.foldr (B := fun _ => Raw) (fun _ => id) (fun i => unitR (k' i))
    (fun i j t => multR (k' i) (if Arena.Paths.bit (w i) (x i) j then v i j else unitR (k' i)) t)
    (bUnit k) (bMult time term z.right.left)

theorem bToken (n : Num s d') (k : Num s k') (h : ModeOK s d' w) (a : Pixel s x) :
    Builds s (fun i => tokenR (w i) (x i) (k' i)) :=
  bGuard n k (bBoxRepeat n (bPayload n ((k.add n).add n) h a (bParams d' (k.add n))))

/-! Interpret the finite recipes directly as output syntax. -/
def opsR (k : Nat) (l r : Raw) (u : Both d → Raw) : Algebra (Fin d) Raw :=
  ⟨unitR k,closed (numeral 2) k,multR k,feed l,feed r,fun i x => app (u i) x⟩

theorem raw_use (e : Names Γ) (l r : StateTm d Γ) (u : RepliesTm d Γ) (x : Tm Γ C)
    (p : Recipe (Fin d)) :
    raw (use (syntaxOps l r u) x p) e k =
      use (opsR k (raw l e k) (raw r e k) (fun j => raw (u j) e k)) (raw x e k) p := by
  let R : Tm Γ C → Raw → Prop := fun v z => raw v e k = z
  have a : Related R (syntaxOps l r u)
      (opsR k (raw l e k) (raw r e k) (fun j => raw (u j) e k)) := by
    constructor
    · rfl
    · rfl
    · rintro _ _ _ _ rfl rfl
      rfl
    · intro f g h
      have eq : (fun j => raw (f j) e k) = g := funext h
      exact (raw_supply l f e).trans (congrArg _ eq)
    · intro f g h
      have eq : (fun j => raw (f j) e k) = g := funext h
      exact (raw_supply r f e).trans (congrArg _ eq)
    · rintro _ _ _ rfl
      rfl
  exact a.use (x := x) rfl p

def bodyR (k : Nat) (l r : Raw) (u : Both d → Raw) (p : Recipe (Fin d)) :=
  lam C (use (opsR (k+1) l r u) (name k) p)

def sampleR (d k : Nat) (v : Raw) := feed (d := d) v (fun _ => unitR k)

def identityR (k : Nat) := lam C (name k)

theorem raw_body (e : Names Γ) (l r : StateTm d Γ) (u : RepliesTm d Γ)
    (p : Recipe (Fin d)) :
    raw (bodyTm l r u p) e k =
      bodyR k (raw l e (k+1)) (raw r e (k+1)) (fun j => raw (u j) e (k+1)) p := by
  rw [bodyTm,raw,raw_use,raw_shift,raw_shift]
  simp only [raw_shift]
  rfl

theorem raw_sample (e : Names Γ) (v : StateTm d Γ) :
    raw (sampleTm v) e k = sampleR d k (raw v e k) := raw_supply _ _ _

/-! Colour pairs and the order in which they occur in each table. -/
def pairCode (p : Both d) := node (num p.1.val) (num p.2.val)

abbrev Pairs (s : I → Raw) (d : I → Nat) (l : ∀ i, List (Both (d i))) :=
  Series s (fun _ => pairCode) l

theorem bPair (a : Pixel s x) (b : Pixel s y) :
    Builds s (fun i => pairCode (x i,y i)) := a.node b

theorem bPairs (n : Num s d') :
    Pairs s d' (fun i => (List.finRange (d' i)).flatMap
      fun a => (List.finRange (d' i)).map fun b => (a,b)) := by
  apply n.finRange.flatMap
  let r := lookupEnv s d'
  have h := Builds.input r
  apply (n.finRange.pull (fun j : Σ i, Fin (d' i) => j.1) h.left).map
  have src := Builds.input (lookupEnv r (fun j => d' j.1))
  exact src.left.right.node src.right

abbrev Table (s : I → Raw) (d : I → Nat) (u : ∀ i, Both (d i) → Raw) :=
  ∀ {J : Type} {t : J → Raw} (r : J → I), Builds t (fun j => s (r j)) →
    ∀ (p : ∀ j, Both (d (r j))), Builds t (fun j => pairCode (p j)) →
      Builds t (fun j => u (r j) (p j))

end Matching.Adversary.Run.Print

/-! Conventional prefix notation for the public decision problem.
A leaf is 0. A binary node is 1 followed by its two subtrees.
The compiler's escaped queue representation remains internal. -/
namespace Matching.Adversary.Run

open Source
variable {I : Type} {s : I → Tree}

def prefixBits : Tree → Source.Bits
  | .nil => [false]
  | .node u v => true :: (prefixBits u ++ prefixBits v)

def output (P : Problem) : Source.Bits := prefixBits (Print.encode P)

theorem prefixProgram : Words id prefixBits := by
  apply Builds.treeRec (fun x => cells truth (prefixBits x))
  let f := fun j : Tree × Tree =>
    Tree.node (cells truth (prefixBits j.1)) (cells truth (prefixBits j.2))
  have l : Words f (fun j => prefixBits j.1) := (Builds.input f).left
  have r : Words f (fun j => prefixBits j.2) := (Builds.input f).right
  exact (Bit.fixed f true).node (l.append r)

theorem outputProgram {q : I → Problem} (h : Builds s (fun i => Print.encode (q i))) :
    Words s (fun i => output (q i)) :=
  prefixProgram.along (fun i => Print.encode (q i)) h

end Matching.Adversary.Run
