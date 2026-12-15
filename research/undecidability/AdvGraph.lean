import AdvQueueMachine

/-! # Reused states and the chain of predecessors -/

/-! A step can use any earlier state. Writing also saves a tag.
The final state determines one chain of predecessors. We keep a
placeholder for each write outside this chain. -/
namespace Matching.Adversary.Queue

open Colours (Hue Pattern)

inductive Graph : Nat → Nat → Type where
  | stop {k n} (s : Fin k) : Graph k n
  | write {k n} (s : Fin k) (b : Bool) (w : Graph (k+1) (n+1)) : Graph k n
  | read {k n} (s : Fin k) (j : Fin n) (w : Graph (k+1) n) : Graph k n

inductive Slice : Nat → Type where
  | stop {n} : Slice n
  | write {n} (b : Bool) (w : Slice (n+1)) : Slice n
  | skip {n} (w : Slice (n+1)) : Slice n
  | read {n} (j : Fin n) (w : Slice n) : Slice n

variable {k n : Nat} {α : Type}

def slice : {k n : Nat} → Graph k n → Fin k × Slice n
  | _, _, .stop i => (i,.stop)
  | _, _, .write i b w =>
      let u := slice w
      Fin.cases (i,.write b u.2) (fun j => (j,.skip u.2)) u.1
  | _, _, .read i j w =>
      let u := slice w
      Fin.cases (i,.read j u.2) (fun l => (l,u.2)) u.1

def satisfies (g : Game α) : {k n : Nat} → Graph k n → (Fin k → α) → Pattern n → Prop
  | _, _, .stop i, s, _ => g.ok (s i) = true
  | _, _, .write i b w, s, x => ∀ d,
      satisfies g w (extendBy (g.put (s i) b d).2 s) (extendBy (g.put (s i) b d).1 x)
  | _, _, .read i j w, s, x => satisfies g w (extendBy (g.get (s i) (x j)) s) x

def solved (g : Game α) (w : Graph 1 0) :=
  satisfies g w (fun _ => g.start) Fin.elim0

/-- A step outside the chain has its own state and bit. Keep the
universal branch even though we no longer know that state. -/
def follows (g : Game α) : {n : Nat} → Slice n → α → Pattern n → Prop
  | _, .stop, s, _ => g.ok s = true
  | _, .write b w, s, x => ∀ d,
      follows g w (g.put s b d).2 (extendBy (g.put s b d).1 x)
  | _, .skip w, s, x => ∃ v b, ∀ d, follows g w s (extendBy (g.put v b d).1 x)
  | _, .read j w, s, x => follows g w (g.get s (x j)) x

theorem ancestor (g : Game α) (w : Graph k n) (s : Fin k → α) (x : Pattern n)
    (h : satisfies g w s x) : follows g (slice w).2 (s (slice w).1) x := by
  induction w with
  | stop => exact h
  | write i b w ih =>
    have p (d) := ih _ _ (h d)
    rw [slice]
    generalize slice w = u at *
    rcases u with ⟨j,t⟩
    cases j using Fin.cases with
    | zero => exact fun d => p d
    | succ j => exact ⟨s i,b,fun d => p d⟩
  | read i j w ih =>
    have p := ih _ _ h
    rw [slice]
    generalize slice w = u at *
    rcases u with ⟨l,t⟩
    cases l using Fin.cases <;> exact p

end Matching.Adversary.Queue

/-! Relabel only the writes on the selected chain. At this point
the pruning operation can fail if a read points outside that chain. -/
namespace Matching.Adversary.Queue

open Colours (Hue Pattern)
variable {n m : Nat} {α : Type}

abbrev Labels (n m : Nat) := Fin n → Option (Fin m)

def save (r : Labels n m) : Labels (n+1) (m+1) :=
  extendBy (some 0) (fun j => (r j).map Fin.succ)

def dropLabel (r : Labels n m) : Labels (n+1) m := extendBy none r

inductive Prune : {n m : Nat} → Labels n m → Slice n → Plan m → Prop where
  | stop {n m : Nat} (r : Labels n m) : Prune r .stop .stop
  | skip {n m : Nat} {r : Labels n m} {w : Slice (n+1)} {p : Plan m} :
      Prune (dropLabel r) w p → Prune r (.skip w) p
  | write {n m : Nat} {r : Labels n m} {w : Slice (n+1)} {p : Plan (m+1)} (b : Bool) :
      Prune (save r) w p → Prune r (.write b w) (.write b p)
  | read {n m : Nat} {r : Labels n m} {w : Slice n} {p : Plan m} {j : Fin n} {i : Fin m} :
      r j = some i → Prune r w p → Prune r (.read j w) (.read i p)

def agreesOn (r : Labels n m) (x : Pattern n) (y : Pattern m) :=
  ∀ j i, r j = some i → x j = y i

variable {r : Labels n m} {x : Pattern n} {y : Pattern m}

theorem agreesOn.skip (k : agreesOn r x y) (c : Hue) :
    agreesOn (dropLabel r) (extendBy c x) y := by
  intro j i h
  cases j using Fin.cases with
  | zero => cases h
  | succ j => exact k j i h

theorem agreesOn.write (k : agreesOn r x y) (c : Hue) :
    agreesOn (save r) (extendBy c x) (extendBy c y) := by
  intro j i h
  cases j using Fin.cases with
  | zero =>
    cases h
    rfl
  | succ j =>
    change (r j).map Fin.succ = some i at h
    cases e : r j with
    | none => rw [e] at h; cases h
    | some a =>
      rw [e] at h
      cases h
      exact k j a e

theorem preserve (g : Game α) {w : Slice n} {p : Plan m} (t : Prune r w p) (s : α)
    (k : agreesOn r x y) (h : follows g w s x) : wins g p s y := by
  induction t generalizing s with
  | stop => exact h
  | skip _ ih =>
    obtain ⟨v,b,u⟩ := h
    exact ih s (k.skip _) (u false)
  | write _ _ ih => exact fun d => ih _ (k.write _) (h d)
  | read e _ ih =>
    rw [follows,k _ _ e] at h
    exact ih _ k h

end Matching.Adversary.Queue

/-! Every skipped write can issue a colour with right bit one, even
when its own state is rejecting. On the selected path keep every tail
bit zero. A single read of a skipped write then makes success impossible. -/
namespace Matching.Adversary.Queue

open Colours (Hue Pattern)
variable {n m : Nat}

def stamp : Game Cursor := { fifo with
  put := fun s b d => match s with
    | none => (mark false d,none)
    | some _ => fifoPut s b d }

theorem marked (s : Cursor) (b : Bool) : rightBit (stamp.put s b true).1 = true := by
  rcases s with _|⟨t,h⟩
  · rfl
  · cases t <;> rfl

theorem stamp_dead (w : Plan n) (u : Pattern n) : ¬ wins stamp w none u := by
  induction w with
  | stop => exact Bool.false_ne_true
  | read _ _ ih => exact ih u
  | write _ _ ih => exact fun k => ih (extendBy 0 u) (k false)

theorem stamp_iff (w : Plan n) (s : Cursor) (u : Pattern n) :
    wins stamp w s u ↔ wins fifo w s u := by
  induction w generalizing s with
  | stop => rfl
  | read j _ ih => exact ih _ _
  | write b w ih =>
    rcases s with _|⟨t,h⟩
    · exact iff_of_false (stamp_dead _ _) (dead _ _)
    · exact forall_congr' fun _ => ih _ _

def lost (s : Cursor) := s = none ∨ s = some (false,true)

theorem lost_read {s : Cursor} (e : lost s) (j : Hue) : lost (stamp.get s j) := by
  rcases e with rfl|rfl
  · exact Or.inl rfl
  · have v : ∀ i, lost (stamp.get (some (false,true)) i) := by
      unfold lost
      decide
    exact v j

theorem cannot_finish (w : Slice n) (s : Cursor) (e : lost s)
    (u : Pattern n) : ¬ follows stamp w s u := by
  induction w generalizing s with
  | stop =>
    rcases e with rfl|rfl <;> exact Bool.false_ne_true
  | write b w ih =>
    intro h
    apply ih _ _ _ (h false)
    rcases e with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | read j w ih => exact ih _ (lost_read e _) _
  | skip w ih =>
    rintro ⟨v,b,f⟩
    exact ih s e _ (f false)

def painted (r : Labels n m) (u : Pattern n) :=
  ∀ j, rightBit (u j) = (r j).isNone

variable {r : Labels n m} {u : Pattern n}

theorem painted.skip (p : painted r u) (v : Cursor) (b : Bool) :
    painted (dropLabel r) (extendBy (stamp.put v b true).1 u) := by
  intro j
  cases j using Fin.cases with
  | zero => exact marked v b
  | succ j => exact p j

theorem painted.write (p : painted r u) : painted (save r) (extendBy 0 u) := by
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    change rightBit (u j) = ((r j).map Fin.succ).isNone
    rw [p j]
    cases r j <;> rfl

theorem no_orphan (w : Slice n) (p : painted r u)
    (h : follows stamp w stamp.start u) : ∃ v, Prune r w v := by
  induction w generalizing m with
  | stop => exact ⟨_,.stop _⟩
  | write b w ih =>
    obtain ⟨v,k⟩ := ih p.write (h false)
    exact ⟨_,.write b k⟩
  | skip w ih =>
    obtain ⟨s,b,q⟩ := h
    obtain ⟨v,k⟩ := ih (p.skip s b) (q true)
    exact ⟨_,.skip k⟩
  | read j w ih =>
    have a := p j
    cases e : r j with
    | none =>
      rw [e] at a
      have l : ∀ i, rightBit i = true → lost (stamp.get stamp.start i) := by
        unfold lost
        decide
      exact (cannot_finish w _ (l _ a) _ h).elim
    | some i =>
      rw [e] at a
      have k : ∀ c, rightBit c = false → stamp.get stamp.start c = stamp.start := by decide
      rw [follows,k _ a] at h
      obtain ⟨v,hv⟩ := ih p h
      exact ⟨_,.read e hv⟩

end Matching.Adversary.Queue

/-! Reusing earlier states never enlarges the accepted language. -/
namespace Matching.Adversary.Queue

open Colours (Pattern)
variable {n k m : Nat} {α : Type}

def straight {k : Nat} (i : Fin k) : {n : Nat} → Plan n → Graph k n
  | _, .stop => .stop i
  | _, .write b w => .write i b (straight (k := k+1) 0 w)
  | _, .read j w => .read i j (straight (k := k+1) 0 w)

theorem straight_iff (g : Game α) (i : Fin k) (w : Plan n) (s : Fin k → α) (x : Pattern n) :
    satisfies g (straight i w) s x ↔ wins g w (s i) x := by
  induction w generalizing k with
  | stop => rfl
  | write b w ih =>
    rw [straight,satisfies,wins]
    exact forall_congr' fun _ => ih (k := k+1) 0 _ _
  | read j w ih =>
    rw [straight,satisfies,wins]
    exact ih (k := k+1) 0 _ _

theorem path (w : Graph 1 0) (h : solved stamp w) :
    ∃ p : Plan 0, ∀ {α : Type} (g : Game α), solved g w → won g p := by
  let r : Labels 0 0 := Fin.elim0
  have a : painted r Fin.elim0 := fun i => Fin.elim0 i
  have f := ancestor stamp w (fun _ => stamp.start) _ h
  obtain ⟨p,k⟩ := no_orphan (slice w).2 a f
  exact ⟨p,fun g b => preserve g k _ (fun i => Fin.elim0 i)
    (ancestor g w (fun _ => g.start) _ b)⟩

theorem graphs (M : Machine m) :
    acceptsQueue M ↔ ∃ w : Graph 1 0, solved stamp w ∧ solved (dataGame M) w := by
  rw [commonPlan]
  constructor
  · rintro ⟨p,a,b⟩
    refine ⟨straight 0 p, (straight_iff _ _ _ _ _).mpr ?_, (straight_iff _ _ _ _ _).mpr b⟩
    exact (stamp_iff _ _ _).mpr a
  · rintro ⟨w,a,b⟩
    obtain ⟨p,k⟩ := path w a
    exact ⟨p,(stamp_iff p _ _).mp (k stamp a),k _ b⟩

end Matching.Adversary.Queue

/-! Uniform two-input instructions. A step binds two new registers.
One special name, separate from all registers, stands for an escape.
The truth of each test is evaluated on the same straight plan. -/
namespace Matching.Adversary.Arena

inductive Act
  | put (b : Bool)
  | get
  deriving DecidableEq, Repr

abbrev Name (n : Nat) := Option (Fin n)
abbrev Env (D : Type) (n : Nat) := Name n → D

variable {D E : Type} {n : Nat}

def change (g : D) (u : Fin n → D) : Env D n
  | none => g
  | some j => u j

def begin (g s : D) : Env D 1 := change g (fun _ => s)

def bind (u : Env D n) (p : D × D) : Env D (n+2) :=
  change (u none) (Queue.extendBy p.1 (Queue.extendBy p.2 (fun i => u (some i))))

theorem bind_first (u : Env D n) (p : D × D) : bind u p (some 0) = p.1 := rfl
theorem bind_second (u : Env D n) (p : D × D) : bind u p (some 1) = p.2 := rfl

def older : Name n → Name (n+2) := Option.map (fun i => i.succ.succ)

theorem bind_older (u : Env D n) (p : D × D) (i : Name n) : bind u p (older i) = u i := by
  cases i <;> rfl

def moveNames (f : D → E) (u : Env D n) := fun i => f (u i)

theorem bind_map (f : D → E) (u : Env D n) (p : D × D) :
    moveNames f (bind u p) = bind (moveNames f u) (f p.1,f p.2) := by
  funext i
  rcases i with _|i
  · rfl
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

structure Game (D : Type) where
  initial : D
  accept : D → Bool
  next : Act → D → D → Option (Bool → D × D)

structure Board (D : Type) where
  ghost : D
  game : Bool → Game D

inductive Plan : Nat → Type where
  | stop {n : Nat} (s : Name n) : Plan n
  | step {n : Nat} (a : Act) (s t : Name n) (w : Plan (n+2)) : Plan n

def plays (g : Game D) : {n : Nat} → Plan n → Env D n → Prop
  | _, .stop i, u => g.accept (u i) = true
  | _, .step a i j w, u => ∃ f, g.next a (u i) (u j) = some f ∧
      ∀ b, plays g w (bind u (f b))

def common (B : Board D) := ∃ p : Plan 1, ∀ i,
  plays (B.game i) p (begin B.ghost (B.game i).initial)

/-! Rows, register names and changes of variables

The two equations use the same test rows. One distinguished name
denotes the first, expendable register. Old names survive the
introduction of two new slots. -/
inductive Mode (D : Type)
  | high | low | kill | mix
  | same (i : D) | group (i : D)
  | game (i : Bool)
  deriving DecidableEq

structure Row (D : Type) (n : Nat) where
  mode : Mode D
  slots : Env D n

abbrev Index (n m : Nat) := Fin n → Name m

variable {m : Nat}

def point (ρ : Index n m) : Name n → Name m
  | none => none
  | some i => ρ i

def pull (ρ : Index n m) (w : Row D m) : Row D n :=
  ⟨w.mode,w.slots ∘ point ρ⟩

def more (w : Row D n) (p : D × D) : Row D (n+2) :=
  ⟨w.mode,bind w.slots p⟩

def compIndex {n m l : Nat} (ρ : Index n m) (τ : Index m l) : Index n l :=
  fun i => point τ (ρ i)

theorem pull_comp {n m l : Nat} (ρ : Index n m) (τ : Index m l)
    (w : Row D l) : pull ρ (pull τ w) = pull (compIndex ρ τ) w := by
  cases w with
  | mk mode slots =>
      change Row.mk mode (fun i => slots (point τ (point ρ i))) =
        Row.mk mode (fun i => slots (point (compIndex ρ τ) i))
      have hs : (fun i => slots (point τ (point ρ i))) =
          (fun i => slots (point (compIndex ρ τ) i)) := by
        funext i
        cases i with
        | none => rfl
        | some i =>
            cases ρ i with
            | none => rfl
            | some j => rfl
      rw [hs]

def idIndex (n : Nat) : Index n n := fun i => some i

def olderIndex (n : Nat) : Index n (n+2) := fun i => older (some i)

theorem pull_id {n : Nat} (w : Row D n) : pull (idIndex n) w = w := by
  cases w with
  | mk mode slots =>
      change Row.mk mode (fun i => slots (point (idIndex n) i)) = Row.mk mode slots
      have hs : (fun i => slots (point (idIndex n) i)) = slots := by
        funext i
        cases i <;> rfl
      rw [hs]

theorem forget_pair (w : Row D n) (i : D × D) :
    pull (olderIndex n) (more w i) = w := by
  have f : (more w i).slots ∘ point (olderIndex n) = w.slots := by
    funext j
    cases j <;> rfl
  rw [pull,f]
  rfl

end Matching.Adversary.Arena
