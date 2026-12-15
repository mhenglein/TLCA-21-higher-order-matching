import QFController

/-! # Read an accepting run as a plan with single names -/

namespace Matching.Adversary.Five

variable {m : Nat} {M : Queue.Machine m}

inductive QueueTags (p : Bool) : Bool → List Bool → TaggedWord (Hue m) → Prop where
  | nil : QueueTags p p [] []
  | cons {r i b t w} (h : QueueTags p (!r) t w) :
      QueueTags p r (b :: t) ((i,.inr (b,r)) :: w)

theorem enqueue {p r : Bool} {q : List Bool} {w : TaggedWord (Hue m)}
    (h : QueueTags p r q w) (i : Nat) (b : Bool) :
    QueueTags (!p) r (q ++ [b]) (w ++ [(i,.inr (b,p))]) := by
  induction h with
  | nil => exact .cons .nil
  | cons _ ih => exact .cons ih

inductive LiteralScript (M E : Type) : Type → Type 1 where
  | stop {T : Type} (e : E) (t : T) : LiteralScript M E T
  | move {T : Type} (a : M) (s t : T) (k : LiteralScript M E (Bool ⊕ T)) :
      LiteralScript M E T

abbrev Program (M : Queue.Machine m) (T : Type) := LiteralScript (Move m) (End M) T

variable {T F : Type}

def wire (f : F) (i : Slot) : Field (Move m) (End M) F T := .field i f (.point none)
def addr (t : T) : Ref (Move m) (End M) F T := .tag t (.point (.inl false)) (.point (.inl true))

def script {T F : Type} (f : F) : Program M T → Body (Move m) (End M) F T
  | .stop e t => .stop e (wire f) (addr t)
  | .move a s t k => .move a (wire f) (fun b => addr (proj b s t)) (script none k)

def exec {T : Type} {A : Type} (o : Ops (Move m) (End M) A) (p : Frame A)
    (b : T → B A) : Program M T → A
  | .stop e t => o.stop e p (b t)
  | .move a s t k => o.move a p (fun j => b (proj j s t))
      (fun q c => exec o q (Sum.elim c b) k)

theorem script_exec {A : Type} (o : Ops (Move m) (End M) A)
    (p : F → Frame A) (f : F) (b : T → B A) (w : Program M T) :
    run o p b void (script f w) = exec o (p f) b w := by
  induction w generalizing F with
  | stop => rfl
  | move a s t k ih =>
    rw [script,exec,run]
    show o.move a (p f) (fun j => b (proj j s t))
      (fun q c => run o (push q p) (Sum.elim c b) void (script none k)) = _
    congr 1
    funext q c
    exact ih (push q p) none (Sum.elim c b)

theorem literal_wire (i : Slot) (f : F) : Literal i (wire (T := T) (M := M) f i) f :=
  fun _ _ _ _ _ => rfl

theorem literal_addr {ρ : T → Option Nat} {t : T} {n : Nat} (h : ρ t = some n) :
    Reads ρ (addr (F := F) (M := M) t) [n] :=
  ⟨.tag h .point,by simp⟩

inductive Fits : {Y : Type} → (Y → Option Nat) → Nat → Program M Y → Trace M → Prop where
  | stop {Y : Type} {e : End M} {ρ : Y → Option Nat} {n i : Nat} {t : Y}
      (h : ρ t = some i) : Fits ρ n (.stop e t) (.stop e [i])
  | move {Y : Type} {a : Move m} {ρ : Y → Option Nat} {n i : Nat} {s t : Y}
      {k : Program M (Bool ⊕ Y)} {r : List Nat} {p : Trace M}
      (state : ρ s = some i)
      (other : if a.get then ∃ j, r = [j] ∧ ρ t = some j else r = [] ∧ s = t)
      (tail : Fits (grow ρ n a.get) (n+width a.get) k p) :
      Fits ρ n (.move a s t k) (.move a [i] r p)

/-- Build a literal term from a log. The start value x is used as a
default in an empty get, a case excluded by the replay hypothesis. -/
def byLog (M : Queue.Machine m) :
    (w : Source.Log) → {T : Type} → (s : Fin m) → Bool → Bool → T → List T →
      M.final (Source.drive M s w) = true → Program M T
  | [], _, s, p, r, x, _, ok => .stop ⟨⟨s,p,r⟩,ok⟩ x
  | .put b :: w, _, s, p, r, x, pending, ok =>
    .move ⟨⟨s,p,r⟩,false,b⟩ x x
      (byLog M w (M.put s b) (!p) r (.inl false) (pending.map Sum.inr ++ [.inl true]) ok)
  | .get b :: w, _, s, p, r, x, pending, ok =>
    .move ⟨⟨s,p,r⟩,true,b⟩ x (pending.headD x)
      (byLog M w (M.get s b) p (!r) (.inl false) (pending.tail.map Sum.inr) ok)

def PendingNames (ρ : T → Option Nat) (pending : List T) (tags : TaggedWord (Hue m)) :=
  pending.map ρ = tags.map (fun i => some i.1)

theorem names_shift {ρ : T → Option Nat} {pending : List T} {tags : TaggedWord (Hue m)}
    (e : PendingNames ρ pending tags) (n : Nat) (g : Bool) :
    PendingNames (grow ρ n g) (pending.map Sum.inr) tags := by
  rw [PendingNames,List.map_map]
  exact e

theorem log_plan (l : Source.Log) {T : Type} (s : Fin m) (p r : Bool) (x : T)
    (pending : List T) {q : List Bool} {tags : TaggedWord (Hue m)}
    (ok : M.final (Source.drive M s l) = true) (done : Source.replay l q = some [])
    (carry : QueueTags p r q tags) {ρ : T → Option Nat} {i : Nat} (n : Nat)
    (curr : ρ x = some i) (names : PendingNames ρ pending tags) :
    ∃ t : Trace M, Fits ρ n (byLog M l s p r x pending ok) t ∧ logOf t = l ∧
      States M n i ⟨s,p,r⟩ t ∧ Data M n tags t := by
  induction l generalizing T s p r q tags i n with
  | nil =>
    have e : q = [] := Option.some.inj done
    subst q
    cases carry
    let a : End M := ⟨⟨s,p,p⟩,ok⟩
    refine ⟨.stop a [i],?_,rfl,(claim_stop a [i]).1,(claim_stop a [i]).2⟩
    rw [byLog]
    exact .stop curr
  | cons a l ih =>
    cases a with
    | put b =>
      have st : PendingNames (grow ρ n false) (pending.map Sum.inr ++ [.inl true])
          (tags ++ [(n+1,.inr (b,p))]) := by
        rw [PendingNames,List.map_append,List.map_append]
        exact congrArg (· ++ [some (n+1)]) (names_shift names n false)
      obtain ⟨t,fit,dlog,s',d⟩ := ih (M.put s b) (!p) r (.inl false) _ ok done
        (enqueue carry (n+1) b) (n+2) (i := n) rfl st
      let a : Move m := ⟨⟨s,p,r⟩,false,b⟩
      refine ⟨.move a [i] [] t,?_,congrArg (List.cons _) dlog,?_,?_⟩
      · rw [byLog]
        exact .move curr ⟨rfl,rfl⟩ fit
      · unfold States
        rw [(claim_move _ _ _ _).1,(issue_move _ _ _ _ _).1]
        exact congrArg (List.cons _) s'
      · unfold Data at d ⊢
        rw [(claim_move _ _ _ _).2,(issue_move _ _ _ _ _).2]
        simpa [a,tape] using d
    | get b =>
      cases carry with
      | nil => cases done
      | @cons r j c q tags rem =>
        rw [Source.replay] at done
        split at done
        · next eq =>
          subst c
          cases pending with
          | nil => cases names
          | cons y pending =>
            obtain ⟨front,back⟩ := List.cons.inj names
            have st := names_shift (ρ := ρ) (pending := pending) (tags := tags) back n true
            obtain ⟨t,fit,dlog,s',d⟩ := ih (M.get s b) p (!r) (.inl false) _ ok done
              rem (n+1) (i := n) rfl st
            let a : Move m := ⟨⟨s,p,r⟩,true,b⟩
            refine ⟨.move a [i] [j] t,?_,congrArg (List.cons _) dlog,?_,?_⟩
            · rw [byLog]
              exact .move curr ⟨j,rfl,front⟩ fit
            · unfold States
              rw [(claim_move _ _ _ _).1,(issue_move _ _ _ _ _).1]
              exact congrArg (List.cons _) s'
            · unfold Data
              rw [(claim_move _ _ _ _).2,(issue_move _ _ _ _ _).2]
              exact congrArg (List.cons _) d
        · cases done

theorem fit_presents {ρ : T → Option Nat} {n : Nat} {w : Program M T} {p : Trace M}
    (h : Fits ρ n w p) (f : F) :
    Presents (layout M).get (script f w) f ρ n p := by
  induction h generalizing F with
  | stop c => exact .stop (fun i => literal_wire _ _) (literal_addr c)
  | @move Y a ρ n i s t k r p state other tail ih =>
    refine .keep (fun i => literal_wire _ _) ⟨literal_addr state,?_⟩ (ih none)
    change if a.get then Reads ρ (addr t) r else r = []
    split <;> rename_i e
    · rw [ite_eq_left e] at other
      obtain ⟨j,rfl,b⟩ := other
      exact literal_addr b
    · rw [ite_eq_right e] at other
      exact other.1

end Matching.Adversary.Five
