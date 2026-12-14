import AdvGraph

/-! # Translation between queue graphs and register plans -/

/-! A finite arena presentation of the two queue games.

The arena keeps one distinguished ghost value, three colour values, and
the common state slots.  A put binds a colour and a state. A get binds the
ghost and a state.  The latter is the extra name needed to align the two
environments while retaining the queue pattern.
-/
namespace Matching.Adversary.Arena

open Colours (Hue)
open Matching.Adversary.Queue

abbrev Slot (m : Nat) := Fin (m + 9)

def stateSlot (m : Nat) (i : Fin (m + 5)) : Slot m :=
  ⟨i.val, by omega⟩

def hueSlot (m : Nat) (i : Hue) : Slot m :=
  ⟨m + 5 + i.val, by omega⟩

def ghostSlot (m : Nat) : Slot m :=
  ⟨m + 8, by omega⟩

def stateCode {α : Type} {m : Nat} (r : Representation α (m + 5)) (s : α) : Slot m :=
  stateSlot m (r.pack s)

def hueCode (m : Nat) (i : Hue) : Slot m := hueSlot m i

def decodeState {α : Type} {m : Nat} (r : Representation α (m + 5))
    (d : Slot m) : Option α :=
  if h : d.val < m + 5 then some (r.unpack ⟨d.val, h⟩) else none

def decodeHue {m : Nat} (d : Slot m) : Option Hue :=
  if _h : d.val = m + 5 then some 0
  else if _h : d.val = m + 6 then some 1
  else if _h : d.val = m + 7 then some 2
  else none

def queueGame {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) : Game (Slot m) where
  initial := stateCode r g.start
  accept := fun d =>
    match decodeState r d with
    | some s => g.ok s
    | none => false
  next := fun a s t =>
    match a with
    | .put b =>
        match decodeState r s with
        | none => none
        | some q => some (fun d =>
            let z := g.put q b d
            (hueCode m z.1, stateCode r z.2))
    | .get =>
        match decodeState r s, decodeHue t with
        | some q, some i => some (fun _ => (ghostSlot m, stateCode r (g.get q i)))
        | _, _ => none

def board (M : Queue.Machine m) : Board (Slot m) where
  ghost := ghostSlot m
  game := fun b => if b then
    queueGame (Queue.dataRep M) (Queue.dataGame M)
  else
    queueGame (Queue.fifoRep m) Queue.stamp

theorem decodeState_code {α : Type} {m : Nat} (r : Representation α (m + 5)) (s : α) :
    decodeState r (stateCode r s) = some s := by
  unfold decodeState stateCode stateSlot
  simp [r.left]

theorem decodeHue_code {m : Nat} (i : Hue) : decodeHue (hueCode m i) = some i := by
  unfold decodeHue hueCode hueSlot
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.cases with
      | zero => simp
      | succ i => exact Fin.elim0 i

theorem decodeState_hue {α : Type} {m : Nat} (r : Representation α (m + 5)) (i : Hue) :
    decodeState r (hueCode m i) = none := by
  unfold decodeState hueCode hueSlot
  simp

theorem decodeState_ghost {α : Type} {m : Nat} (r : Representation α (m + 5)) :
    decodeState r (ghostSlot m) = none := by
  unfold decodeState ghostSlot
  simp

theorem decodeHue_state {α : Type} {m : Nat} (r : Representation α (m + 5)) (s : α) :
    decodeHue (stateCode r s) = none := by
  unfold decodeHue stateCode stateSlot
  change (if _h : (r.pack s).val = m + 5 then some 0
    else if _h : (r.pack s).val = m + 6 then some 1
    else if _h : (r.pack s).val = m + 7 then some 2 else none) = none
  have hp := (r.pack s).isLt
  have h5 : ¬ (r.pack s).val = m + 5 := by omega
  have h6 : ¬ (r.pack s).val = m + 6 := by omega
  have h7 : ¬ (r.pack s).val = m + 7 := by omega
  simp [h5,h6,h7]

theorem decodeHue_ghost {m : Nat} : decodeHue (ghostSlot m) = none := by
  unfold decodeHue ghostSlot
  simp

theorem queueGame_initial {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) : (queueGame r g).initial = stateCode r g.start := rfl

theorem queueGame_accept_code {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) (s : α) : (queueGame r g).accept (stateCode r s) = g.ok s := by
  simp [queueGame,decodeState_code]

theorem queueGame_accept_ghost {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) : (queueGame r g).accept (ghostSlot m) = false := by
  simp [queueGame,decodeState_ghost]

end Matching.Adversary.Arena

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

/-! Semantic preservation for the name translations. -/
namespace Matching.Adversary.Arena

open Colours (Hue)
open Matching.Adversary.Queue

theorem queue_next_put {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) (s : α) (b : Bool) (t : Slot m) :
    (queueGame r g).next (.put b) (stateCode r s) t =
      some (fun d => (hueCode m (g.put s b d).1, stateCode r (g.put s b d).2)) := by
  simp [queueGame,decodeState_code]

theorem queue_next_get {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) (s : α) (i : Hue) :
    (queueGame r g).next .get (stateCode r s) (hueCode m i) =
      some (fun _ => (ghostSlot m, stateCode r (g.get s i))) := by
  simp [queueGame,decodeState_code,decodeHue_code]

theorem plays_compile {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) (fr : FwdRef n k l) (u : Env (Slot m) n)
    (s : Fin k → α) (p : Fin l → Hue) (w : Plan n)
    (rel : FwdRelated r fr u s p)
    (h : plays (queueGame r g) w u) :
    ∃ q, compile fr w = some q ∧ Queue.satisfies g q s p := by
  induction w generalizing k l with
  | stop x =>
      cases e : fr.state x with
      | none =>
          cases f : fr.label x with
          | none =>
              have bad : (queueGame r g).accept (u x) = false := by
                rw [rel x]
                simp [queueGame,fwdValue,e,f,decodeState_ghost]
              change (queueGame r g).accept (u x) = true at h
              rw [bad] at h
              cases h
          | some j =>
              have bad : (queueGame r g).accept (u x) = false := by
                rw [rel x]
                simp [queueGame,fwdValue,e,f,decodeState_hue]
              change (queueGame r g).accept (u x) = true at h
              rw [bad] at h
              cases h
      | some i =>
          refine ⟨.stop i,?_,?_⟩
          · simp [compile,e]
          · change (queueGame r g).accept (u x) = true at h
            rw [rel x] at h
            simp [queueGame,fwdValue,e,decodeState_code] at h
            exact h
  | step a x y w ih =>
      cases a with
      | put b =>
          rcases h with ⟨f,hf,hs⟩
          cases e : fr.state x with
          | none =>
              cases q : fr.label x with
              | none =>
                  have bad : (queueGame r g).next (.put b) (u x) (u y) = none := by
                    rw [rel x,rel y]
                    simp [queueGame,fwdValue,e,q,decodeState_ghost]
                  rw [bad] at hf
                  cases hf
              | some z =>
                  have bad : (queueGame r g).next (.put b) (u x) (u y) = none := by
                    rw [rel x,rel y]
                    simp [queueGame,fwdValue,e,q,decodeState_hue]
                  rw [bad] at hf
                  cases hf
          | some i =>
              have hf' : f = fun d =>
                  (hueCode m (g.put (s i) b d).1, stateCode r (g.put (s i) b d).2) := by
                have z := hf
                rw [rel x] at z
                simp [fwdValue,e,queue_next_put] at z
                exact z.symm
              subst f
              obtain ⟨q,hq,hqplay⟩ := ih (fr := putFwd fr)
                (u := bind u (hueCode m (g.put (s i) b false).1,
                  stateCode r (g.put (s i) b false).2))
                (s := extendBy (g.put (s i) b false).2 s)
                (p := extendBy (g.put (s i) b false).1 p)
                (fwd_put_related r g fr u s p rel i b false)
                (hs false)
              refine ⟨.write i b q,?_,?_⟩
              · simp [compile,e,hq]
              · intro d
                obtain ⟨qd,hqd,hplayd⟩ := ih (fr := putFwd fr)
                  (u := bind u (hueCode m (g.put (s i) b d).1,
                    stateCode r (g.put (s i) b d).2))
                  (s := extendBy (g.put (s i) b d).2 s)
                  (p := extendBy (g.put (s i) b d).1 p)
                  (fwd_put_related r g fr u s p rel i b d)
                  (hs d)
                have same : qd = q := by
                  apply Option.some.inj
                  exact hqd.symm.trans hq
                subst qd
                exact hplayd
      | get =>
          rcases h with ⟨f,hf,hs⟩
          cases e : fr.state x with
          | none =>
              cases q : fr.label x with
              | none =>
                  have bad : (queueGame r g).next .get (u x) (u y) = none := by
                    rw [rel x,rel y]
                    simp [queueGame,fwdValue,e,q,decodeState_ghost]
                  rw [bad] at hf
                  cases hf
              | some z =>
                  have bad : (queueGame r g).next .get (u x) (u y) = none := by
                    rw [rel x,rel y]
                    simp [queueGame,fwdValue,e,q,decodeState_hue]
                  rw [bad] at hf
                  cases hf
          | some i =>
              cases e' : fr.state y with
              | none =>
                  cases q : fr.label y with
                  | none =>
                      have bad : (queueGame r g).next .get (u x) (u y) = none := by
                        rw [rel x,rel y]
                        simp [queueGame,fwdValue,e,e',q,decodeState_code,decodeHue_ghost]
                      rw [bad] at hf
                      cases hf
                  | some z =>
                      have hf' : f = fun _ =>
                          (ghostSlot m, stateCode r (g.get (s i) (p z))) := by
                        have qf := hf
                        rw [rel x,rel y] at qf
                        simp [fwdValue,e,e',q,queue_next_get] at qf
                        exact qf.symm
                      subst f
                      obtain ⟨qg,hq,hqplay⟩ := ih (fr := getFwd fr)
                        (u := bind u (ghostSlot m, stateCode r (g.get (s i) (p z))))
                        (s := extendBy (g.get (s i) (p z)) s) (p := p)
                        (fwd_get_related r g fr u s p rel i z) (hs false)
                      refine ⟨.read i z qg,?_,?_⟩
                      · simp [compile,e,q,hq]
                      · exact hqplay
              | some z =>
                  cases q : fr.label y with
                  | none =>
                      have bad : (queueGame r g).next .get (u x) (u y) = none := by
                        rw [rel x,rel y]
                        simp [queueGame,fwdValue,e,e',decodeState_code,decodeHue_state]
                      rw [bad] at hf
                      cases hf
                  | some z' =>
                      have en : fr.state y ≠ none := by
                        intro hstate
                        rw [hstate] at e'
                        cases e'
                      have impossible : fr.label y = none :=
                        (fr.disjoint y).resolve_left en
                      rw [impossible] at q
                      cases q

theorem plays_lift {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) (br : BackRef n k l) (u : Env (Slot m) n)
    (s : Fin k → α) (p : Fin l → Hue) (w : Queue.Graph k l)
    (rel : BackRelated r br u s p)
    (h : Queue.satisfies g w s p) :
    plays (queueGame r g) (lift br w) u := by
  induction w generalizing n with
  | stop i =>
      change (queueGame r g).accept (u (br.state i)) = true
      rw [rel.2.1 i]
      simp [queueGame,decodeState_code] at h ⊢
      exact h
  | write i b w ih =>
      change ∃ f, (queueGame r g).next (.put b) (u (br.state i)) (u none) = some f ∧
        ∀ d, plays (queueGame r g) (lift (putBack br) w) (bind u (f d))
      refine ⟨fun d => (hueCode m (g.put (s i) b d).1,
        stateCode r (g.put (s i) b d).2),?_,?_⟩
      · rw [rel.2.1 i,rel.1]
        exact queue_next_put r g (s i) b _
      · intro d
        apply ih (br := putBack br)
          (u := bind u (hueCode m (g.put (s i) b d).1,
            stateCode r (g.put (s i) b d).2))
          (s := extendBy (g.put (s i) b d).2 s)
          (p := extendBy (g.put (s i) b d).1 p)
        · exact back_put_related r br u s p rel
            (g.put (s i) b d).1 (g.put (s i) b d).2
        · exact h d
  | read i j w ih =>
      change ∃ f, (queueGame r g).next .get (u (br.state i)) (u (br.label j)) = some f ∧
        ∀ d, plays (queueGame r g) (lift (getBack br) w) (bind u (f d))
      refine ⟨fun _ => (ghostSlot m, stateCode r (g.get (s i) (p j))),?_,?_⟩
      · rw [rel.2.1 i,rel.2.2 j]
        exact queue_next_get r g (s i) (p j)
      · intro d
        apply ih (br := getBack br)
          (u := bind u (ghostSlot m, stateCode r (g.get (s i) (p j))))
          (s := extendBy (g.get (s i) (p j)) s) (p := p)
        · exact back_get_related r br u s p rel (g.get (s i) (p j))
        · exact h

theorem common_graph (M : Queue.Machine m) :
    common (board M) ↔
      ∃ w : Queue.Graph 1 0, Queue.solved Queue.stamp w ∧
        Queue.solved (Queue.dataGame M) w := by
  constructor
  · rintro ⟨p,hp⟩
    have hf := hp false
    have hd := hp true
    have hf' : plays (queueGame (Queue.fifoRep m) Queue.stamp) p
        (begin (ghostSlot m)
          (stateCode (Queue.fifoRep m) Queue.stamp.start)) := by
      simpa [board,queueGame_initial] using hf
    have hd' : plays (queueGame (Queue.dataRep M) (Queue.dataGame M)) p
        (begin (ghostSlot m)
          (stateCode (Queue.dataRep M) (Queue.dataGame M).start)) := by
      simpa [board,queueGame_initial] using hd
    obtain ⟨w,hfw,hfwin⟩ := plays_compile
      (Queue.fifoRep m) Queue.stamp initFwd _ (fun _ => Queue.stamp.start)
      Fin.elim0 p (initFwd_related (Queue.fifoRep m) Queue.stamp) hf'
    obtain ⟨v,hdw,hdwin⟩ := plays_compile
      (Queue.dataRep M) (Queue.dataGame M) initFwd _
      (fun _ => (Queue.dataGame M).start) Fin.elim0 p
      (initFwd_related (Queue.dataRep M) (Queue.dataGame M)) hd'
    have eq : v = w := by
      apply Option.some.inj
      exact hdw.symm.trans hfw
    subst v
    exact ⟨w,by simpa [Queue.solved] using hfwin,by simpa [Queue.solved] using hdwin⟩
  · rintro ⟨w,hf,hd⟩
    refine ⟨lift initBack w,?_⟩
    intro b
    cases b with
    | false =>
        have h : plays (queueGame (Queue.fifoRep m) Queue.stamp)
            (lift initBack w)
            (begin (ghostSlot m)
              (stateCode (Queue.fifoRep m) Queue.stamp.start)) :=
          plays_lift (Queue.fifoRep m) Queue.stamp initBack _
            (fun _ => Queue.stamp.start) Fin.elim0 w
            (initBack_related (Queue.fifoRep m) Queue.stamp) hf
        simpa [board,queueGame_initial] using h
    | true =>
        have h : plays (queueGame (Queue.dataRep M) (Queue.dataGame M))
            (lift initBack w)
            (begin (ghostSlot m)
              (stateCode (Queue.dataRep M) (Queue.dataGame M).start)) :=
          plays_lift (Queue.dataRep M) (Queue.dataGame M) initBack _
            (fun _ => (Queue.dataGame M).start) Fin.elim0 w
            (initBack_related (Queue.dataRep M) (Queue.dataGame M)) hd
        simpa [board,queueGame_initial] using h

theorem board_iff (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ common (board M) :=
  (Queue.graphs M).trans (common_graph M).symm

end Matching.Adversary.Arena
