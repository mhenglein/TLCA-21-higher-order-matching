import QFColour
import AdvRun

/-! # Attach the two lists to the original finite binary controller -/

namespace Matching.Adversary.Five

structure State (m : Nat) where
  q : Fin m
  put : Bool
  get : Bool
  deriving DecidableEq

structure Move (m : Nat) where
  src : State m
  get : Bool
  bit : Bool
  deriving DecidableEq

variable {m : Nat} (M : Queue.Machine m)

abbrev End := {s : State m // M.final s.q = true}
abbrev Hue (m : Nat) := State m ⊕ (Bool × Bool)
abbrev Trace := Plan (Move m) (End M)

def start : State m := ⟨M.start,false,false⟩

def dest (a : Move m) : State m :=
  if a.get then ⟨M.get a.src.q a.bit,a.src.put,!a.src.get⟩
  else ⟨M.put a.src.q a.bit,!a.src.put,a.src.get⟩

def tape (a : Move m) : Hue m :=
  .inr (a.bit, if a.get then a.src.get else a.src.put)

def layout : Layout (Move m) (End M) (Hue m) where
  get := Move.get
  initial := .inl (start M)
  source := fun a => .inl a.src
  dest := fun a => .inl (dest M a)
  data := tape
  stop := fun e => .inl e.val

def isData : Hue m → Bool
  | .inl _ => false
  | .inr _ => true

abbrev Ok (n : Nat) (P : Trace M) := Scoped (layout M).get n P

def issue (b : Bool) (n : Nat) (P : Trace M) :=
  choose (part isData b) (born n (events (layout M) P))

def claim (b : Bool) (P : Trace M) :=
  choose (part isData b) (used (events (layout M) P))

def States (n r : Nat) (s : State m) (P : Trace M) :=
  claim M false P = (r, .inl s) :: issue M false n P

def Data (n : Nat) (pending : TaggedWord (Hue m)) (P : Trace M) :=
  claim M true P = pending ++ issue M true n P

theorem initial_ledger (P : Trace M) :
    Balanced isData (ledger (layout M) P) ↔ States M 1 0 (start M) P ∧ Data M 1 [] P := by
  have a : choose (part (@isData m) false) (born 0 (ledger (layout M) P)) =
      (0,.inl (start M)) :: issue M false 1 P := by
    apply List.filter_cons_of_pos
    rfl
  have b : choose (part (@isData m) true) (born 0 (ledger (layout M) P)) =
      issue M true 1 P := by
    apply List.filter_cons_of_neg
    simp [part,isData,layout]
  constructor
  · intro h
    exact ⟨(h false).trans a,(h true).trans b⟩
  · rintro ⟨x,y⟩ g
    cases g
    · exact x.trans a.symm
    · exact y.trans b.symm

variable {M}

theorem claim_stop (e : End M) (w : List Nat) :
    claim M false (.stop e w) = colour (.inl e.val) w ∧
    claim M true (.stop e w) = [] := by
  simp [claim,events,used,choose_colour,part,layout,isData]

theorem issue_stop (e : End M) (w : List Nat) (b : Bool) (n : Nat) :
    issue M b n (.stop e w) = [] := rfl

theorem claim_move (a : Move m) (l r : List Nat) (P : Trace M) :
    claim M false (.move a l r P) = colour (.inl a.src) l ++ claim M false P ∧
    claim M true (.move a l r P) =
      if a.get then colour (tape a) r ++ claim M true P else claim M true P := by
  unfold claim
  simp only [events,show (layout M).get = Move.get from rfl]
  cases e : a.get <;> simp [used,choose_append,choose_colour,part,tape,layout,isData]

theorem issue_move (a : Move m) (l r : List Nat) (P : Trace M) (n : Nat) :
    issue M false n (.move a l r P) =
      (n,.inl (dest M a)) :: issue M false (n+width a.get) P ∧
    issue M true n (.move a l r P) =
      if a.get then issue M true (n+1) P
      else (n+1,tape a) :: issue M true (n+2) P := by
  unfold issue
  simp only [events,show (layout M).get = Move.get from rfl]
  cases e : a.get <;> simp [born,choose,part,width,layout,tape,isData]

theorem ok_move (a : Move m) (l r : List Nat) (P : Trace M) (n : Nat) :
    Ok M n (.move a l r P) ↔ Earlier n l ∧
      (if a.get then Earlier n r else r = []) ∧ Ok M (n+width a.get) P := Iff.rfl

theorem state_lower {P : Trace M} {n : Nat} (h : Ok M n P) :
    (issue M false n P).length + 1 ≤ (claim M false P).length := by
  induction P generalizing n with
  | stop e w =>
    change Earlier n w at h
    rw [(claim_stop _ _).1,issue_stop]
    cases w with
    | nil => exact False.elim (h.1 rfl)
    | cons => simp [colour]
  | move a l r p ih =>
    obtain ⟨g,_,tail⟩ := (ok_move _ _ _ _ _).mp h
    rw [(claim_move _ _ _ _).1,(issue_move _ _ _ _ _).1]
    have k := ih tail
    have hp := List.length_pos_iff.mpr g.1
    simp only [List.length_cons,List.length_append,colour,List.length_map]
    omega

theorem state_stop {e : End M} {w : List Nat} {n r : Nat} {s : State m}
    (h : States M n r s (.stop e w)) : w = [r] ∧ e.val = s := by
  unfold States at h
  rw [(claim_stop _ _).1,issue_stop] at h
  cases w with
  | nil => cases h
  | cons i w =>
    simp [colour] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    exact ⟨rfl,rfl⟩

theorem state_step {a : Move m} {l t : List Nat} {P : Trace M} {n r : Nat} {s : State m}
    (ok : Ok M n (.move a l t P)) (h : States M n r s (.move a l t P)) :
    l = [r] ∧ a.src = s ∧ States M (n+width a.get) n (dest M a) P := by
  have g := state_lower ((ok_move _ _ _ _ _).mp ok).2.2
  unfold States at h
  rw [(claim_move _ _ _ _).1,(issue_move _ _ _ _ _).1] at h
  have e := congrArg List.length h
  simp only [List.length_append,colour,List.length_map,List.length_cons] at e
  have b := ((ok_move _ _ _ _ _).mp ok).1.1
  have ll : l.length = 1 := by
    have := List.length_pos_iff.mpr b
    omega
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp ll
  obtain ⟨a,b⟩ := List.cons.inj h
  obtain ⟨rfl,e⟩ := Prod.mk.inj a
  exact ⟨rfl,Sum.inl.inj e,b⟩

inductive Alternates : Bool → TaggedWord (Hue m) → Prop where
  | nil (p) : Alternates p []
  | cons {p bit i t} (h : Alternates (!p) t) :
      Alternates p ((i,.inr (bit,p)) :: t)

theorem alternating {P : Trace M} {n r : Nat} {s : State m}
    (ok : Ok M n P) (h : States M n r s P) :
    Alternates s.put (issue M true n P) := by
  induction P generalizing n r s with
  | stop => exact .nil _
  | move a l t P ih =>
    obtain ⟨_,rfl,u⟩ := state_step ok h
    have k := ih ((ok_move _ _ _ _ _).mp ok).2.2 u
    rw [(issue_move _ _ _ _ _).2]
    cases g : a.get with
    | true => simpa [dest,g,width] using k
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,tape,g]
      apply Alternates.cons
      simpa [dest,g,width] using k

theorem issue_later {P : Trace M} {n i : Nat} {c : Hue m}
    (h : (i,c) ∈ issue M true n P) : n ≤ i := by
  apply names_later (all _) n (events (layout M) P)
  rw [names_born]
  exact in_selection.mpr ⟨c,(List.mem_filter.mp h).1,rfl⟩

theorem first_datum {P : Trace M} {n i : Nat} {c : Hue m} {pending w : TaggedWord (Hue m)}
    (h : (i,c) :: w = pending ++ issue M true n P) (lt : i < n) :
    ∃ rest, pending = (i,c) :: rest ∧ w = rest ++ issue M true n P := by
  cases pending with
  | nil =>
    have m : (i,c) ∈ issue M true n P := by rw [← List.nil_append (issue M true n P),← h]; exact .head _
    exact False.elim (Nat.not_lt.mpr (issue_later m) lt)
  | cons t pending =>
    obtain ⟨rfl,e⟩ := List.cons.inj h
    exact ⟨_,rfl,e⟩

theorem one_get {b p : Bool} {r : List Nat} {w : TaggedWord (Hue m)} (ne : r ≠ [])
    (h : Alternates p (colour (.inr (b,p)) r ++ w)) :
    ∃ i, r = [i] ∧ Alternates (!p) w := by
  cases r with
  | nil => exact False.elim (ne rfl)
  | cons i r =>
    simp only [colour,List.map_cons,List.cons_append] at h
    cases h with
    | cons k =>
      cases r with
      | nil => exact ⟨i,rfl,k⟩
      | cons j r =>
        simp only [List.map_cons,List.cons_append] at k
        cases p <;> cases k

def value : Hue m → Bool
  | .inl _ => false
  | .inr (b,_) => b

def contents (p : TaggedWord (Hue m)) := p.map (fun x => value x.2)

def action (a : Move m) : Source.Action :=
  if a.get then .get a.bit else .put a.bit

def logOf : Trace M → Source.Log
  | .stop _ _ => []
  | .move a _ _ p => action a :: logOf p

def ValidLog (M : Queue.Machine m) (l : Source.Log) :=
  Source.accepts M l ∧ Source.replay l [] = some []

theorem trace_follows {P : Trace M} {n r : Nat} {s : State m}
    {q : TaggedWord (Hue m)}
    (ok : Ok M n P) (st : States M n r s P) (d : Data M n q P)
    (alt : Alternates s.get (claim M true P)) :
    M.final (Source.drive M s.q (logOf P)) = true ∧
      Source.replay (logOf P) (contents q) = some [] := by
  induction P generalizing n r s q with
  | stop e w =>
    obtain ⟨_,rfl⟩ := state_stop st
    unfold Data at d
    rw [(claim_stop _ _).2,issue_stop,List.append_nil] at d
    subst q
    exact ⟨e.property,rfl⟩
  | move a l t P ih =>
    obtain ⟨_,rfl,st'⟩ := state_step ok st
    obtain ⟨_,right,k⟩ := (ok_move _ _ _ _ _).mp ok
    unfold Data at d
    rw [(claim_move _ _ _ _).2,(issue_move _ _ _ _ _).2] at d
    rw [(claim_move _ _ _ _).2] at alt
    cases g : a.get with
    | false =>
      simp only [g,Bool.false_eq_true,↓reduceIte] at d alt
      let q' := q ++ [(n+1,tape a)]
      have a' : Data M (n+width a.get) q' P := by
        simpa [Data,q',g,width] using d
      have z := ih k st' a' (by simpa [dest,g] using alt)
      simpa [q',contents,tape,value,dest,g,logOf,action,Source.drive,Source.transit,
        Source.replay] using z
    | true =>
      simp only [g,↓reduceIte,tape] at right d alt
      obtain ⟨i,rfl,ar⟩ := one_get right.1 alt
      have lt := right.2 i (.head _)
      have h : (i,Sum.inr (a.bit,a.src.get)) :: claim M true P =
          q ++ issue M true (n+1) P := d
      obtain ⟨rest,rfl,v⟩ := first_datum h (Nat.lt_succ_of_lt lt)
      have z := ih k st' (q := rest) (by simpa [Data,g,width] using v)
        (by simpa [dest,g] using ar)
      simpa [dest,g,contents,value,logOf,action,Source.drive,Source.transit,
        Source.replay] using z

theorem from_lists {P : Trace M} {n r : Nat} {s : State m}
    {q : TaggedWord (Hue m)}
    (ok : Ok M n P) (st : States M n r s P) (d : Data M n q P)
    (alt : Alternates s.get (claim M true P)) :
    Queue.Runs M s.q (contents q) :=
  (Source.runs_log _ _ _).mpr ⟨logOf P,trace_follows ok st d alt⟩

theorem plan_log {P : Trace M} (ok : Ok M 1 P)
    (h : Balanced isData (ledger (layout M) P)) : ValidLog M (logOf P) := by
  obtain ⟨st,d⟩ := (initial_ledger M P).mp h
  have alt : Alternates (start M).get (claim M true P) := by
    rw [d]
    exact alternating ok st
  exact trace_follows ok st d alt

theorem plan_runs {P : Trace M} (ok : Ok M 1 P)
    (h : Balanced isData (ledger (layout M) P)) : Queue.acceptsQueue M :=
  (Source.runs_log _ _ _).mpr ⟨logOf P,plan_log ok h⟩

def Accepted (M : Queue.Machine m) (t : Body (Move m) (End M) Unit Unit) :=
  Structural (layout M).get t ∧
    ∀ a, wordRow (layout M) (exam isData a) t Nat.succ 0 = 1

theorem accepted_log {t : Body (Move m) (End M) Unit Unit}
    (h : Accepted M t) : ∃ p : Trace M, Presents Move.get t () initial 1 p ∧ ValidLog M (logOf p) := by
  obtain ⟨p,e,ok⟩ := extract_plan h.1
  have b := scoped_ledger (layout M) ok
  refine ⟨p,e,plan_log ok ?_⟩
  apply balance_of_pass b
  intro a
  rw [← Nat.zero_add (points _ _ _),← times_succ,← row_score (layout M) _ e]
  exact h.2 a

theorem controller_of_body {t : Body (Move m) (End M) Unit Unit}
    (h : Accepted M t) : Queue.acceptsQueue M := by
  obtain ⟨p,_,e⟩ := accepted_log h
  exact (Source.runs_log _ _ _).mpr ⟨logOf p,e⟩

end Matching.Adversary.Five
