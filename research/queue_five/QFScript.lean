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

def Under (n : Nat) (w : TaggedWord (Hue m)) := ∀ a ∈ w, a.1 < n

def Single (M : Queue.Machine m) : Trace M → Prop
  | .stop _ w => ∃ i, w = [i]
  | .move a l r t => (∃ i, l = [i]) ∧ (a.get = true → ∃ i, r = [i]) ∧ Single M t

theorem lists_of_run {q : List Bool} {s : Fin m} (h : Queue.Runs M s q)
    (p r : Bool) {w : TaggedWord (Hue m)} {i n : Nat}
    (carry : QueueTags p r q w) (lt : i < n) (earlier : Under n w) :
    ∃ t : Trace M, Ok M n t ∧ Single M t ∧ States M n i ⟨s,p,r⟩ t ∧ Data M n w t := by
  induction h generalizing p r w i n with
  | @stop s f =>
    cases carry with
    | nil =>
      let e : End M := ⟨⟨s,p,p⟩,f⟩
      refine ⟨.stop e [i],⟨by simp,fun x a => ?_⟩,⟨i,rfl⟩,?_,?_⟩
      · simpa using (List.mem_singleton.mp a ▸ lt : x < n)
      · exact (claim_stop e [i]).1
      · exact (claim_stop e [i]).2
  | @put s q b _ ih =>
    have bound : Under (n+2) (w ++ [(n+1,Sum.inr (b,p))]) := by
      intro a e
      rcases List.mem_append.mp e with e|e
      · exact Nat.lt_trans (earlier a e) (by omega)
      · rw [List.mem_singleton.mp e]
        simp
    obtain ⟨t,v,sg,st,d⟩ := ih (!p) r (enqueue carry (n+1) b)
      (i := n) (n := n+2) (by omega) bound
    let a : Move m := ⟨⟨s,p,r⟩,false,b⟩
    refine ⟨.move a [i] [] t,?_,?_,?_,?_⟩
    · rw [ok_move]
      exact ⟨⟨by simp,by simpa using lt⟩,rfl,v⟩
    · exact ⟨⟨i,rfl⟩,⟨(by intro e; cases e),sg⟩⟩
    · unfold States
      rw [(claim_move _ _ _ _).1,(issue_move _ _ _ _ _).1]
      exact congrArg (List.cons _) st
    · unfold Data at d ⊢
      rw [(claim_move _ _ _ _).2,(issue_move _ _ _ _ _).2]
      simpa [a,tape] using d
  | @get s q b _ ih =>
    cases carry with
    | @cons r j _ _ tail e =>
      have t : j < n := earlier _ (.head _)
      have bd : Under (n+1) tail :=
        fun a h => Nat.lt_succ_of_lt (earlier a (.tail _ h))
      obtain ⟨u,v,sg,st,d⟩ := ih p (!r) e (i := n) (n := n+1) (Nat.lt_succ_self _) bd
      let a : Move m := ⟨⟨s,p,r⟩,true,b⟩
      refine ⟨.move a [i] [j] u,?_,?_,?_,?_⟩
      · rw [ok_move]
        exact ⟨⟨by simp,by simpa using lt⟩,⟨by simp,by simpa using t⟩,v⟩
      · exact ⟨⟨i,rfl⟩,⟨(fun _ => ⟨j,rfl⟩),sg⟩⟩
      · unfold States
        rw [(claim_move _ _ _ _).1,(issue_move _ _ _ _ _).1]
        exact congrArg (List.cons _) st
      · unfold Data
        rw [(claim_move _ _ _ _).2,(issue_move _ _ _ _ _).2]
        exact congrArg (List.cons _) d

theorem accepting_lists (h : Queue.acceptsQueue M) :
    ∃ p : Trace M, Ok M 1 p ∧ Single M p ∧ Balanced isData (ledger (layout M) p) := by
  obtain ⟨p,ok,s,st,d⟩ := lists_of_run h false false .nil (i := 0) (n := 1)
    (by decide) (by simp [Under])
  exact ⟨p,ok,s,(initial_ledger M p).mpr ⟨st,d⟩⟩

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

def Covered (ρ : T → Option Nat) (n : Nat) := ∀ i, i < n → ∃ t, ρ t = some i

theorem grow_cover {ρ : T → Option Nat} {n : Nat} (h : Covered ρ n) (g : Bool) :
    Covered (grow ρ n g) (n+width g) := by
  intro i a
  by_cases e : i = n
  · subst i
    exact ⟨.inl false,rfl⟩
  by_cases c : i < n
  · obtain ⟨t,q⟩ := h i c
    exact ⟨.inr t,q⟩
  cases g with
  | true => simp [width] at a; omega
  | false =>
    simp [width] at a
    have d : i = n+1 := by omega
    exact ⟨.inl true,d ▸ rfl⟩

theorem fit_plan {n : Nat} {P : Trace M} {ρ : T → Option Nat}
    (cover : Covered ρ n) (ok : Ok M n P) (sg : Single M P) :
    ∃ w, Fits ρ n w P := by
  induction P generalizing n T with
  | stop e w =>
    obtain ⟨i,rfl⟩ := sg
    change Earlier n [i] at ok
    obtain ⟨t,v⟩ := cover i (ok.2 i (.head _))
    exact ⟨_,.stop v⟩
  | move a l r k ih =>
    obtain ⟨⟨i,rfl⟩,h,gs⟩ := sg
    obtain ⟨b,bs,hk⟩ := (ok_move _ _ _ _ _).mp ok
    obtain ⟨w,v⟩ := ih (grow_cover cover a.get) hk gs
    obtain ⟨s,c⟩ := cover i (b.2 i (.head _))
    by_cases g : a.get = true
    · obtain ⟨j,rfl⟩ := h g
      rw [if_pos g] at bs
      obtain ⟨t,f⟩ := cover j (bs.2 j (.head _))
      exact ⟨_,.move (t := t) c (by rw [if_pos g]; exact ⟨j,rfl,f⟩) v⟩
    · rw [if_neg g] at bs
      exact ⟨_,.move (t := s) c (by rw [if_neg g]; exact ⟨bs,rfl⟩) v⟩

theorem fit_presents {ρ : T → Option Nat} {n : Nat} {w : Program M T} {p : Trace M}
    (h : Fits ρ n w p) (f : F) :
    Presents (layout M).get (script f w) f ρ n p := by
  induction h generalizing F with
  | stop c => exact .stop (fun i => literal_wire _ _) (literal_addr c)
  | @move Y a ρ n i s t k r p state other tail ih =>
    refine .keep (fun i => literal_wire _ _) ⟨literal_addr state,?_⟩ (ih none)
    change if a.get then Reads ρ (addr t) r else r = []
    split <;> rename_i e
    · rw [if_pos e] at other
      obtain ⟨j,rfl,b⟩ := other
      exact literal_addr b
    · rw [if_neg e] at other
      exact other.1

end Matching.Adversary.Five
