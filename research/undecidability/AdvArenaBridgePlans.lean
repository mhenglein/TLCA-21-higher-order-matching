import AdvArenaBridge

/-! The name bookkeeping for the bridge between arena plans and queue graphs.

The forward map drops the dummy binding of a get and the ignored
second argument of a put. The reverse map supplies both. -/
namespace Matching.Adversary.Arena

open Colours (Hue)
open Matching.Adversary.Queue

structure FwdRef (n k l : Nat) where
  state : Name n → Option (Fin k)
  state_none : state none = none
  label : Name n → Option (Fin l)
  label_none : label none = none
  disjoint : ∀ x, state x = none ∨ label x = none

def putFwd {n k l : Nat} (r : FwdRef n k l) : FwdRef (n + 2) (k + 1) (l + 1) where
  state := fun x => match x with
    | none => none
    | some i => Fin.cases none (fun j =>
        Fin.cases (some 0) (fun q => (r.state (some q)).map Fin.succ) j) i
  state_none := rfl
  label := fun x => match x with
    | none => none
    | some i => Fin.cases (some 0) (fun j =>
        Fin.cases none (fun q => (r.label (some q)).map Fin.succ) j) i
  label_none := rfl
  disjoint := by
    intro x
    cases x with
    | none => exact Or.inl rfl
    | some i =>
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Or.inr rfl
        | succ i =>
          rcases r.disjoint (some i) with h|h
          · left
            change Option.map Fin.succ (r.state (some i)) = none
            simp [h]
          · right
            change Option.map Fin.succ (r.label (some i)) = none
            simp [h]

def getFwd {n k l : Nat} (r : FwdRef n k l) : FwdRef (n + 2) (k + 1) l where
  state := fun x => match x with
    | none => none
    | some i => Fin.cases none (fun j =>
        Fin.cases (some 0) (fun q => (r.state (some q)).map Fin.succ) j) i
  state_none := rfl
  label := fun x => match x with
    | none => none
    | some i => Fin.cases none (fun j =>
        Fin.cases none (fun q => r.label (some q)) j) i
  label_none := rfl
  disjoint := by
    intro x
    cases x with
    | none => exact Or.inl rfl
    | some i =>
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Or.inr rfl
        | succ i =>
          rcases r.disjoint (some i) with h|h
          · left
            change Option.map Fin.succ (r.state (some i)) = none
            simp [h]
          · right
            exact h

def initFwd : FwdRef 1 1 0 where
  state := fun x => match x with
    | none => none
    | some _ => some 0
  state_none := rfl
  label := fun _ => none
  label_none := rfl
  disjoint := by
    intro x
    cases x with
    | none => exact Or.inl rfl
    | some _ => exact Or.inr rfl

theorem putFwd_state_new {n k l : Nat} (r : FwdRef n k l) :
    (putFwd r).state (some 1) = some 0 := by rfl

theorem putFwd_label_new {n k l : Nat} (r : FwdRef n k l) :
    (putFwd r).label (some 0) = some 0 := by rfl

theorem putFwd_state_old {n k l : Nat} (r : FwdRef n k l) (i : Name n) :
    (putFwd r).state (older i) = (r.state i).map Fin.succ := by
  cases i with
  | none => simp [putFwd,older,r.state_none]
  | some i => rfl

theorem putFwd_label_old {n k l : Nat} (r : FwdRef n k l) (i : Name n) :
    (putFwd r).label (older i) = (r.label i).map Fin.succ := by
  cases i with
  | none => simp [putFwd,older,r.label_none]
  | some i => rfl

theorem getFwd_state_new {n k l : Nat} (r : FwdRef n k l) :
    (getFwd r).state (some 1) = some 0 := by rfl

theorem getFwd_label_new {n k l : Nat} (r : FwdRef n k l) :
    (getFwd r).label (some 0) = none := by rfl

theorem getFwd_state_old {n k l : Nat} (r : FwdRef n k l) (i : Name n) :
    (getFwd r).state (older i) = (r.state i).map Fin.succ := by
  cases i with
  | none => simp [getFwd,older,r.state_none]
  | some i => rfl

theorem getFwd_label_old {n k l : Nat} (r : FwdRef n k l) (i : Name n) :
    (getFwd r).label (older i) = r.label i := by
  cases i with
  | none => simp [getFwd,older,r.label_none]
  | some i => rfl

def compile : {n k l : Nat} → FwdRef n k l → Plan n → Option (Queue.Graph k l)
  | _, _, _, r, .stop s => (r.state s).map Queue.Graph.stop
  | _, _, _, r, .step (.put b) s _ w =>
      match r.state s with
      | none => none
      | some i => (compile (putFwd r) w).map (Queue.Graph.write i b)
  | _, _, _, r, .step .get s t w =>
      match r.state s, r.label t with
      | some i, some j => (compile (getFwd r) w).map (Queue.Graph.read i j)
      | _, _ => none

def fwdValue {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (fr : FwdRef n k l) (s : Fin k → α) (p : Fin l → Hue) (x : Name n) : Slot m :=
  match fr.state x with
  | some i => stateCode r (s i)
  | none =>
      match fr.label x with
      | some j => hueCode m (p j)
      | none => ghostSlot m

def FwdRelated {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (fr : FwdRef n k l) (u : Env (Slot m) n) (s : Fin k → α) (p : Fin l → Hue) : Prop :=
  ∀ x, u x = fwdValue r fr s p x

theorem initFwd_related {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) :
    FwdRelated r initFwd
      (begin (ghostSlot m) (stateCode r g.start))
      (fun _ => g.start) Fin.elim0 := by
  intro x
  cases x with
  | none => rfl
  | some i =>
    have : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

theorem fwd_put_related {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α)
    (fr : FwdRef n k l) (u : Env (Slot m) n) (s : Fin k → α) (p : Fin l → Hue)
    (rel : FwdRelated r fr u s p) (i : Fin k) (b d : Bool) :
    FwdRelated r (putFwd fr)
      (bind u (hueCode m (g.put (s i) b d).1,
        stateCode r (g.put (s i) b d).2))
      (extendBy (g.put (s i) b d).2 s)
      (extendBy (g.put (s i) b d).1 p) := by
  intro x
  cases x with
  | none =>
      change u none = _
      rw [rel none]
      simp [fwdValue,putFwd,fr.state_none,fr.label_none]
  | some j =>
    cases j using Fin.cases with
    | zero =>
      change hueCode m (g.put (s i) b d).1 = _
      unfold fwdValue
      simp [putFwd,Queue.extendBy]
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        change stateCode r (g.put (s i) b d).2 = _
        unfold fwdValue
        have hs : (putFwd fr).state (some (Fin.succ (0 : Fin (n + 1)))) = some 0 := by rfl
        rw [hs]
        simp [Queue.extendBy]
      | succ j =>
        cases e : fr.state (some j) with
        | none =>
          cases f : fr.label (some j) with
          | none =>
            have h := rel (some j)
            rw [show some j.succ.succ = older (some j) by rfl, bind_older]
            unfold fwdValue
            rw [putFwd_state_old,putFwd_label_old]
            simp [fwdValue,e,f,h]
          | some q =>
            have h := rel (some j)
            rw [show some j.succ.succ = older (some j) by rfl, bind_older]
            unfold fwdValue
            rw [putFwd_state_old,putFwd_label_old]
            simp [fwdValue,e,f,h,Queue.extendBy]
        | some q =>
          have h := rel (some j)
          rw [show some j.succ.succ = older (some j) by rfl, bind_older]
          unfold fwdValue
          rw [putFwd_state_old,putFwd_label_old]
          simp [fwdValue,e,h,Queue.extendBy]

theorem fwd_get_related {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α)
    (fr : FwdRef n k l) (u : Env (Slot m) n) (s : Fin k → α) (p : Fin l → Hue)
    (rel : FwdRelated r fr u s p) (i : Fin k) (j : Fin l) :
    FwdRelated r (getFwd fr)
      (bind u (ghostSlot m, stateCode r (g.get (s i) (p j))))
      (extendBy (g.get (s i) (p j)) s) p := by
  intro x
  cases x with
  | none =>
      change u none = _
      rw [rel none]
      simp [fwdValue,getFwd,fr.state_none,fr.label_none]
  | some q =>
    cases q using Fin.cases with
    | zero =>
      change ghostSlot m = _
      unfold fwdValue
      simp [getFwd]
    | succ q =>
      cases q using Fin.cases with
      | zero =>
        change stateCode r (g.get (s i) (p j)) = _
        unfold fwdValue
        have hs : (getFwd fr).state (some (Fin.succ (0 : Fin (n + 1)))) = some 0 := by rfl
        rw [hs]
        simp [Queue.extendBy]
      | succ q =>
        cases e : fr.state (some q) with
        | none =>
          cases f : fr.label (some q) with
          | none =>
            have h := rel (some q)
            rw [show some q.succ.succ = older (some q) by rfl, bind_older]
            unfold fwdValue
            rw [getFwd_state_old,getFwd_label_old]
            simp [fwdValue,e,f,h]
          | some z =>
            have h := rel (some q)
            rw [show some q.succ.succ = older (some q) by rfl, bind_older]
            unfold fwdValue
            rw [getFwd_state_old,getFwd_label_old]
            simp [fwdValue,e,f,h]
        | some z =>
          have h := rel (some q)
          rw [show some q.succ.succ = older (some q) by rfl, bind_older]
          unfold fwdValue
          rw [getFwd_state_old,getFwd_label_old]
          simp [fwdValue,e,h,Queue.extendBy]

structure BackRef (n k l : Nat) where
  state : Fin k → Name n
  label : Fin l → Name n

def putBack {n k l : Nat} (r : BackRef n k l) : BackRef (n + 2) (k + 1) (l + 1) where
  state := Fin.cases (some 1) (fun i => older (r.state i))
  label := Fin.cases (some 0) (fun i => older (r.label i))

def getBack {n k l : Nat} (r : BackRef n k l) : BackRef (n + 2) (k + 1) l where
  state := Fin.cases (some 1) (fun i => older (r.state i))
  label := fun i => older (r.label i)

def initBack : BackRef 1 1 0 where
  state := fun _ => some 0
  label := Fin.elim0

theorem putBack_state_new {n k l : Nat} (r : BackRef n k l) :
    (putBack r).state 0 = some 1 := by rfl

theorem putBack_state_old {n k l : Nat} (r : BackRef n k l) (i : Fin k) :
    (putBack r).state i.succ = older (r.state i) := by rfl

theorem putBack_label_new {n k l : Nat} (r : BackRef n k l) :
    (putBack r).label 0 = some 0 := by rfl

theorem putBack_label_old {n k l : Nat} (r : BackRef n k l) (i : Fin l) :
    (putBack r).label i.succ = older (r.label i) := by rfl

theorem getBack_state_new {n k l : Nat} (r : BackRef n k l) :
    (getBack r).state 0 = some 1 := by rfl

theorem getBack_state_old {n k l : Nat} (r : BackRef n k l) (i : Fin k) :
    (getBack r).state i.succ = older (r.state i) := by rfl

theorem getBack_label_old {n k l : Nat} (r : BackRef n k l) (i : Fin l) :
    (getBack r).label i = older (r.label i) := by rfl

def BackRelated {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (br : BackRef n k l) (u : Env (Slot m) n) (s : Fin k → α) (p : Fin l → Hue) : Prop :=
  u none = ghostSlot m ∧
    (∀ i, u (br.state i) = stateCode r (s i)) ∧
    (∀ j, u (br.label j) = hueCode m (p j))

theorem initBack_related {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) :
    BackRelated r initBack
      (begin (ghostSlot m) (stateCode r g.start))
      (fun _ => g.start) Fin.elim0 := by
  refine ⟨rfl,?_,?_⟩
  · intro i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  · intro i
    exact Fin.elim0 i

theorem back_put_related {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (br : BackRef n k l) (u : Env (Slot m) n) (s : Fin k → α) (p : Fin l → Hue)
    (rel : BackRelated r br u s p) (c : Hue) (q : α) :
    BackRelated r (putBack br)
      (bind u (hueCode m c, stateCode r q))
      (extendBy q s) (extendBy c p) := by
  refine ⟨?_,?_,?_⟩
  · change u none = ghostSlot m
    exact rel.1
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [putBack_state_new]
      rfl
    | succ i =>
      rw [putBack_state_old,bind_older]
      simp [Queue.extendBy]
      exact rel.2.1 i
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [putBack_label_new]
      rfl
    | succ i =>
      rw [putBack_label_old,bind_older]
      simp [Queue.extendBy]
      exact rel.2.2 i

theorem back_get_related {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (br : BackRef n k l) (u : Env (Slot m) n) (s : Fin k → α) (p : Fin l → Hue)
    (rel : BackRelated r br u s p) (q : α) :
    BackRelated r (getBack br)
      (bind u (ghostSlot m, stateCode r q))
      (extendBy q s) p := by
  refine ⟨?_,?_,?_⟩
  · change u none = ghostSlot m
    exact rel.1
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [getBack_state_new]
      rfl
    | succ i =>
      rw [getBack_state_old,bind_older]
      simp [Queue.extendBy]
      exact rel.2.1 i
  · intro i
    rw [getBack_label_old,bind_older]
    exact rel.2.2 i

def lift : {n k l : Nat} → BackRef n k l → Queue.Graph k l → Plan n
  | _, _, _, r, .stop i => .stop (r.state i)
  | _, _, _, r, .write i b w =>
      .step (.put b) (r.state i) none (lift (putBack r) w)
  | _, _, _, r, .read i j w =>
      .step .get (r.state i) (r.label j) (lift (getBack r) w)

end Matching.Adversary.Arena
