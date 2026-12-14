import StirlingBoundParameters

/-!
Definition 4.3 and Figure 3, specialized to the two possible shapes of
the right terms. Only the upper bound on the number of *finite complete*
plays is needed. No game characterization or termination theorem is used.

Addresses distinguish even identical subtrees. A stack represents a map
on the variables in scope, in de Bruijn order. Its entries retain the
other stack and the position number at which they were stored. A block
and its head share an address and are distinguished by the state.
-/
namespace Matching.StirlingBound.Game
noncomputable section
open Classical

inductive Name where
  | con (ty : Ty) (serial : Nat)
  | var (index : Nat)

inductive Node where
  | mk (binders : Nat) (head : Name) (children : List Node)

def depthIndex : {Γ : Ctx} → {a : Ty} → Var Γ a → Nat
  | _, _, .vz => 0
  | _, _, .vs x => depthIndex x + 1

def arena : {Γ : Ctx} → {a : Ty} → Tm Γ a → Node
  | _, _, .var x => .mk 0 (.var (depthIndex x)) []
  | _, a, .con i => .mk 0 (.con a i) []
  | _, _, .lam t =>
    let .mk n h c := arena t
    .mk (n+1) h c
  | _, _, .app f u =>
    let .mk n h c := arena f
    .mk n h (c ++ [arena u])

/- Read Definition 7.9 directly on the tree of saturated heads.
    Each outgoing edge passes an atomic leaf, even at ground type. -/
mutual
  def branchSize : Node → Nat
    | .mk _ _ cs => childSizes cs
  def childSizes : List Node → Nat
    | [] => 0
    | c :: cs => max (branchSize c + 1) (childSizes cs)
end

theorem child_append (cs : List Node) (c : Node) :
    childSizes (cs ++ [c]) = max (childSizes cs) (branchSize c + 1) := by
  induction cs with
  | nil => simp [childSizes]
  | cons d ds ih => rw [List.cons_append,childSizes,ih,childSizes,Nat.max_assoc]

theorem arena_size {Γ : Ctx} {a : Ty} (t : Tm Γ a) : branchSize (arena t) = tiles t := by
  induction t with
  | var | con => rfl
  | lam t h =>
    rw [arena,tiles,← h]
    cases arena t; rfl
  | app f u h k =>
    rw [arena,tiles,← h,← k]
    cases arena f
    exact child_append _ _

structure Site where
  path : List Nat
  node : Node

def root (t : Node) : Site := ⟨[],t⟩

def children (s : Site) : List Site :=
  let .mk _ _ l := s.node
  l.zipIdx.map (fun (n,i) => ⟨s.path ++ [i+1],n⟩)

def label (s : Site) : Name :=
  let .mk _ h _ := s.node
  h

inductive Entry where
  | save (s : Site) (other : List Entry) (atMove : Nat)

abbrev Stack := List Entry

def bind (old : Stack) (values : List Site) (other : Stack) (m : Nat) : Stack :=
  (values.reverse.map (fun s => .save s other m)) ++ old

/-- Ground closure of a single goal. The two equation indices are 0 and 1. -/
structure Demand where
  wrapped : Bool
  bit : Bool

def Demand.term (r : Demand) : Tm [] o := goal r.wrapped r.bit

theorem goal_shape (r : Demand) :
    arena r.term = if r.wrapped then
      .mk 0 (.con (o ⇒ o) 2) [.mk 0 (.con o r.bit.toNat) []]
    else .mk 0 (.con o r.bit.toNat) [] := by
  rcases r with ⟨w,b⟩
  cases w <;> cases b <;> rfl

inductive State where
  | args (ls : List Site) (r : Demand)
  | val (l : Site) (r : Demand)
  | empty (r : Demand)
  | final (matched : Bool)

structure Position where
  m : Nat
  t : Site
  q : State
  theta : Stack
  xi : Stack

def terminal (p : Position) := match p.q with
  | .final _ => True
  | _ => False

/-- Figure 3A. A3 restores the value's saved left environment. -/
def moveA (m : Nat) (t : Site) (ls : List Site) (r : Demand) (θ ξ : Stack) :
    List Position :=
  let θ' := bind θ ls ξ m
  match label t with
  | .con a i =>
    let q := if a = o then State.final (!r.wrapped && decide (i = r.bit.toNat))
      else if r.wrapped && decide (a = (o ⇒ o)) && decide (i = 2)
        then State.empty r else State.final false
    [⟨m+1,t,q,θ',ξ⟩]
  | .var j =>
    match θ'[j]? with
    | none => []
    | some (.save l ξ' _) => [⟨m+1,t,.val l r,θ',ξ'⟩]

/-- For B1 or C3 there is one successor per child of the matched
    right head. It is F, so the only possible direction is 1 and the
    resulting demand is ground. No forbidden constants permit C2. -/
def directions (r : Demand) := children (root (arena r.term))

theorem direction_count (r : Demand) : (directions r).length = r.wrapped.toNat := by
  rw [directions,goal_shape]
  cases r with
  | mk w b => cases w <;> rfl

def descend (r : Demand) (s : Site) (k : Site → Position) : List Position :=
  List.zipWith (fun _ child => k child) (directions r) (children s)

def moveB (m : Nat) (t : Site) (r : Demand) (θ ξ : Stack) : List Position :=
  if r.wrapped then
    descend r t (fun child => ⟨m+1,child,.args [] ⟨false,r.bit⟩,θ,ξ⟩)
  else []

def blockWidth (s : Site) :=
  let .mk n _ _ := s.node
  n

/-- After C3, a ground left subterm can still face a higher-type
    variable node. It binds nothing, even if that node has children. -/
def actuals (l t : Site) : List Site := if blockWidth l = 0 then [] else children t

/-- Figure 3C. In C3 the left subterm changes while t stays put.
    In C4 the saved subtree supplies the next lambda block and theta. -/
def moveC (m : Nat) (t l : Site) (r : Demand) (θ ξ : Stack) : List Position :=
  let ξ' := bind ξ (actuals l t) θ m
  match label l with
  | .con a i =>
    if a = o then
      [⟨m+1,t,.final (!r.wrapped && decide (i = r.bit.toNat)),θ,ξ'⟩]
    else if r.wrapped && decide (a = (o ⇒ o)) && decide (i = 2) then
      descend r l (fun child => ⟨m+1,t,.val child ⟨false,r.bit⟩,θ,ξ'⟩)
    else [⟨m+1,t,.final false,θ,ξ'⟩]
  | .var j =>
    match ξ'[j]? with
    | none => []
    | some (.save t' θ' _) => [⟨m+1,t',.args (children l) r,θ',ξ'⟩]

def moves (p : Position) : List Position :=
  match p.q with
  | .args ls r => moveA p.m p.t ls r p.theta p.xi
  | .empty r => moveB p.m p.t r p.theta p.xi
  | .val l r => moveC p.m p.t l r p.theta p.xi
  | .final _ => []

theorem descend_bound (r : Demand) (s : Site) (k : Site → Position) :
    (descend r s k).length ≤ 1 := by
  rw [descend,List.length_zipWith,direction_count]
  apply Nat.le_trans (Nat.min_le_left _ _)
  cases r.wrapped <;> decide

theorem moves_bound (p : Position) : (moves p).length ≤ 1 := by
  unfold moves
  split
  · unfold moveA; dsimp only
    split
    · exact Nat.le_refl _
    · split
      · decide
      · exact Nat.le_refl _
  · unfold moveB; split
    · exact descend_bound _ _ _
    · decide
  · unfold moveC; dsimp only
    split
    · split
      · exact Nat.le_refl _
      · split
        · exact descend_bound _ _ _
        · exact Nat.le_refl _
    · split
      · decide
      · exact Nat.le_refl _
  · decide

theorem deterministic {p q s : Position} (h : q ∈ moves p) (k : s ∈ moves p) : q = s := by
  have b := moves_bound p
  generalize moves p = L at h k b
  cases L with
  | nil => contradiction
  | cons t l =>
    cases l with
    | nil => exact (List.mem_singleton.mp h).trans (List.mem_singleton.mp k).symm
    | cons => simp at b

theorem stopped {p : Position} (f : terminal p) : moves p = [] := by
  unfold terminal at f
  unfold moves
  generalize p.q = u at f ⊢
  cases u <;> simp_all

inductive Trace : Position → List Position → Prop where
  | stop {p : Position} : terminal p → Trace p []
  | step {p q : Position} {l : List Position} :
      q ∈ moves p → Trace q l → Trace p (q :: l)

theorem unique {p : Position} {l r : List Position} (h : Trace p l) (k : Trace p r) :
    l = r := by
  induction h generalizing r with
  | stop f =>
    cases k with
    | stop => rfl
    | step z _ => rw [stopped f] at z; contradiction
  | step z _ ih =>
    cases k with
    | stop f => rw [stopped f] at z; contradiction
    | step u v =>
      obtain rfl := deterministic z u
      rw [ih v]

def complete (p : Position) : List (List Position) :=
  if h : ∃ l, Trace p l then [p :: Classical.choose h] else []

theorem complete_iff (p : Position) (l : List Position) :
    l ∈ complete p ↔ ∃ r, l = p :: r ∧ Trace p r := by
  unfold complete
  split
  · next h =>
    rw [List.mem_singleton]
    constructor
    · exact fun e => ⟨_,e,Classical.choose_spec h⟩
    · rintro ⟨r,rfl,k⟩; rw [unique k (Classical.choose_spec h)]
  · next n =>
    constructor
    · intro h; contradiction
    · rintro ⟨r,_,k⟩; exact (n ⟨_,k⟩).elim

theorem complete_bound (p : Position) : (complete p).length ≤ 1 := by
  unfold complete; split <;> simp

variable {I : Type} {A : Ty}

def initial (p : Experiment I A) (H : I → Bool) (t : Tm [] (X A)) (b : Bool) : Position :=
  ⟨1,root (arena t),.args [root (arena (test p (if b then changed H else star)))]
    ⟨p.wrap,b⟩,[],[]⟩

def plays (p : Experiment I A) (H : I → Bool) (t : Tm [] (X A)) :=
  complete (initial p H t false) ++ complete (initial p H t true)

theorem plays_iff (p : Experiment I A) (H : I → Bool) (t : Tm [] (X A)) (l : List Position) :
    l ∈ plays p H t ↔ ∃ b r, l = initial p H t b :: r ∧ Trace (initial p H t b) r := by
  rw [plays,List.mem_append,complete_iff,complete_iff]
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨b,h⟩
    cases b
    · exact .inl h
    · exact .inr h

theorem plays_once (p : Experiment I A) (H : I → Bool) (t : Tm [] (X A)) :
    (plays p H t).Nodup := by
  have each (u : Position) : (complete u).Nodup := by
    unfold complete; split <;> simp
  refine List.nodup_append.mpr ⟨each _,each _,?_⟩
  intro l hl r hr e
  obtain ⟨_,rfl,_⟩ := (complete_iff _ _).mp hl
  obtain ⟨_,rfl,_⟩ := (complete_iff _ _).mp hr
  have bad := congrArg Position.q (List.cons.inj e).1
  let bit : State → Bool := fun q => match q with
    | .args _ r => r.bit
    | _ => false
  have impossible : false = true := congrArg bit bad
  cases impossible

theorem play_bound (p : Experiment I A) (H : I → Bool) (t : Tm [] (X A)) :
    (plays p H t).length ≤ 2 := by
  rw [plays,List.length_append]
  exact Nat.add_le_add (complete_bound _) (complete_bound _)

end
end Matching.StirlingBound.Game
