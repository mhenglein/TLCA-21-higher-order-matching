import Init

/-! # Ground long bodies for the queue equation

M and E name move and stop parameters. F, T and Z index the available
frames, tags and ground variables. A single additional frame, two
possible additional tags and *no* new ground variable occur in a
child. The second tag of a get and the second argument of a put
can be left unused. We allow arbitrary bodies under all binders.
-/

namespace Matching.Adversary.Five

inductive Slot where
  | a | g | d | s
  deriving DecidableEq, Repr

abbrev U (A : Type) := A → A
abbrev B (A : Type) := A → A → A
abbrev Frame (A : Type) := Slot → U A
abbrev Tags (A : Type) := Bool → B A

inductive Node (M E : Type) : Type → Type → Type → Type 1 where
  | dead : Node M E F T Z
  | point (z : Z) : Node M E F T Z
  | field (i : Slot) (f : F) (t : Node M E F T Z) : Node M E F T Z
  | tag (b : T) (l r : Node M E F T Z) : Node M E F T Z
  | stop (e : E) (u : Slot → Node M E F T (Option Z))
      (v : Node M E F T (Bool ⊕ Z)) : Node M E F T Z
  | move (m : M) (u : Slot → Node M E F T (Option Z))
      (v : Bool → Node M E F T (Bool ⊕ Z))
      (k : Node M E (Option F) (Bool ⊕ T) Z) : Node M E F T Z

structure Ops (M E A : Type) where
  bad : A
  stop : E → Frame A → B A → A
  move : M → Frame A → Tags A → (Frame A → Tags A → A) → A

variable {M E A F T Z : Type}

def push {X Y : Type} (y : Y) (v : X → Y) : Option X → Y
  | none => y
  | some x => v x

def two {X Y : Type} (l r : Y) (v : X → Y) : Bool ⊕ X → Y
  | .inl false => l
  | .inl true => r
  | .inr x => v x

def void {X : Type} : Empty → X := Empty.elim

def run (o : Ops M E A) {F T Z : Type} (p : F → Frame A) (b : T → B A) (z : Z → A) :
    Node M E F T Z → A
  | .dead => o.bad
  | .point y => z y
  | .field i r t => p r i (run o p b z t)
  | .tag q l r => b q (run o p b z l) (run o p b z r)
  | .stop e u v =>
      o.stop e (fun i x => run o p b (push x z) (u i)) (fun l r => run o p b (two l r z) v)
  | .move m u v k =>
      o.move m (fun i x => run o p b (push x z) (u i))
        (fun j l r => run o p b (two l r z) (v j))
        (fun a q => run o (push a p) (Sum.elim q b) z k)

abbrev Body (M E F T : Type) := Node M E F T Empty
abbrev Field (M E F T : Type) := Node M E F T (Option Empty)
abbrev Ref (M E F T : Type) := Node M E F T (Bool ⊕ Empty)

def atField (o : Ops M E A) (p : F → Frame A) (b : T → B A) (u : Field M E F T) (x : A) :=
  run o p b (push x void) u

def atRef (o : Ops M E A) (p : F → Frame A) (b : T → B A) (v : Ref M E F T) (l r : A) :=
  run o p b (two l r void) v

def black {X : Type} (a : A) : X → B A := fun _ _ _ => a
def dark {X : Type} (a : A) : X → Frame A := fun _ _ _ => a
def constU (a : A) : U A := fun _ => a
def set (d : A) (i : Slot) (h : U A) : Frame A := fun j => if j = i then h else constU d
def place {F : Type} (d : A) (i : Slot) (f : F → U A) : F → Frame A := fun r => set d i (f r)

theorem push_set (d : A) (i : Slot) (u : U A) (f : F → U A) :
    push (set d i u) (place d i f) = place d i (push u f) := by
  funext r
  cases r <;> rfl

theorem black_extend (d : A) :
    Sum.elim (black d : Tags A) (black d : T → B A) = black d := by
  funext t
  cases t <;> rfl

def spineOps (M E : Type) : Ops M E Nat where
  bad := 3
  stop := fun _ _ _ => 1
  move := fun _ _ _ k => k (fun _ _ => 3) (black 3)

inductive Spine : {F T : Type} → Body M E F T → Prop where
  | stop {F T : Type} (e u v) : Spine (F := F) (T := T) (.stop e u v)
  | move {F T : Type} {k : Body M E (Option F) (Bool ⊕ T)} (m u v) (tail : Spine k) :
      Spine (.move m u v k)

def depth {F T Z : Type} : Node M E F T Z → Nat
  | .move _ _ _ k => depth k + 1
  | _ => 0

theorem spine_of_run {F T : Type} (t : Body M E F T)
    (h : run (spineOps M E) (dark 3) (black 3) void t = 1) : Spine t := by
  match t with
  | .dead => simp [run, spineOps] at h
  | .point z => cases z
  | .field .. => simp [run, dark] at h
  | .tag .. => simp [run, black] at h
  | .stop e u v => exact .stop e u v
  | .move m u v k =>
    apply Spine.move m u v
    apply spine_of_run k
    rw [run] at h
    change run (spineOps M E) (push (fun _ _ => 3) (dark 3)) (Sum.elim (black 3) (black 3))
      void k = 1 at h
    have e : push (fun _ _ => 3) (dark (X := F) 3) = dark 3 := by
      funext x
      cases x <;> rfl
    rwa [e, black_extend] at h
termination_by depth t
decreasing_by simp [depth]

end Matching.Adversary.Five
