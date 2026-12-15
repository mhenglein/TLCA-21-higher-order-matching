import QFWitness

/-! # The finite list of ports and tests for a machine -/

namespace Matching.Adversary.Five

variable {m : Nat} (M : Queue.Machine m)

def statesAt (q : Fin m) : List (State m) :=
  [⟨q,false,false⟩,⟨q,false,true⟩,⟨q,true,false⟩,⟨q,true,true⟩]

def states (m : Nat) : List (State m) := (List.finRange m).flatMap statesAt

def edges (s : State m) : Alphabet M :=
  [.put ⟨s,false,false⟩,.put ⟨s,false,true⟩,.get ⟨s,true,false⟩,.get ⟨s,true,true⟩]

def stops (s : State m) : Alphabet M :=
  if h : M.final s.q = true then [.stop ⟨s,h⟩] else []

def ports : Alphabet M :=
  (states m).flatMap (edges M) ++ (states m).flatMap (stops M)

theorem state_mem (s : State m) : s ∈ states m := by
  refine List.mem_flatMap.mpr ⟨s.q,List.mem_finRange _,?_⟩
  rcases s with ⟨q,(_|_),(_|_)⟩ <;> simp [statesAt]

theorem ports_complete : Complete M (ports M) := by
  intro p h
  cases p with
  | put a =>
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨a.src,state_mem _,?_⟩)
    rcases a with ⟨s,g,b⟩
    change g = false at h
    subst g
    cases b <;> simp [edges]
  | get a =>
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨a.src,state_mem _,?_⟩)
    rcases a with ⟨s,g,b⟩
    change g = true at h
    subst g
    cases b <;> simp [edges]
  | stop e =>
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e.val,state_mem _,?_⟩)
    simp [stops,e.property]

theorem ports_sound {p : Token M} (h : p ∈ ports M) : Allows M p := by
  rcases List.mem_append.mp h with x|x
  · obtain ⟨s,_,ok⟩ := List.mem_flatMap.mp x
    simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl <;> rfl
  · obtain ⟨s,_,ok⟩ := List.mem_flatMap.mp x
    rw [stops] at ok
    split at ok
    · rw [List.mem_singleton.mp ok]
      exact True.intro
    · cases ok

theorem order_five : (unknown (ports M)).order = 5 :=
  unknown_order (a := ⟨start M,false,false⟩) (ports_complete M _ rfl)

inductive Basic where
  | spine
  | charge (i : Slot)
  | count (i : Slot)
  | first (i : Slot)
  | copy (i : Slot)
  | pair (j i : Slot)
  | path (i : Slot) (side : Bool)
  | scope
  deriving DecidableEq

abbrev Row (m : Nat) := Basic ⊕ Exam (Hue m)

def slots := [Slot.a,.g,.d,.s]

def basics : List Basic :=
  [.spine] ++
  slots.flatMap (fun i => [.charge i,.count i,.first i,.copy i]) ++
  slots.flatMap (fun j => (slots.filter (fun i => i != j)).map (.pair j)) ++
  [.path .a false,.path .a true,.path .g false,.path .g true,.scope]

def among (r : Basic) : Prop :=
  match r with
  | .pair j i => i ≠ j
  | .path i _ => i = .a ∨ i = .g
  | _ => True

theorem basics_iff (r : Basic) : r ∈ basics ↔ among r := by
  cases r with
  | spine | scope => unfold among; simp only; decide
  | charge i | count i | first i | copy i => cases i <;> simp [among] <;> decide
  | pair j i => cases j <;> cases i <;> rw [among] <;> decide
  | path i s => cases i <;> cases s <;> rw [among] <;> decide

def dataTests (m : Nat) : List (Exam (Hue m)) :=
  [.one (.inr (false,false)),.one (.inr (false,true)),
   .one (.inr (true,false)),.one (.inr (true,true))]

def exams (m : Nat) : List (Exam (Hue m)) :=
  [.total,.group false,.group true] ++ (states m).map (fun s => .one (.inl s)) ++ dataTests m

def rows (m : Nat) : List (Row m) :=
  basics.map Sum.inl ++ (exams m).map Sum.inr

theorem row_basic (r : Basic) : (Sum.inl r : Row m) ∈ rows m ↔ among r := by
  simp [rows,basics_iff]

theorem row_exam (z : Exam (Hue m)) : Sum.inr z ∈ rows m := by
  refine List.mem_append_right _ (List.mem_map.mpr ⟨z,?_,rfl⟩)
  cases z with
  | total => simp [exams]
  | group b => cases b <;> simp [exams]
  | one c =>
    rcases c with (s|⟨(_|_),(_|_)⟩)
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨s,state_mem s,rfl⟩))
    all_goals simp [exams,dataTests]

def basicOps : Basic → Ops (Move m) (End M) Nat
  | .spine => spineOps _ _
  | .charge i => charge _ _ i
  | .count i => count _ _ i
  | .first i => first _ _ i
  | .copy i => copy _ _ i
  | .pair j i => pair _ _ j i
  | .path i s => pathOps _ Move.get i s
  | .scope => scopeOps _ Move.get

def basicRoot : Basic → Frame Nat
  | .spine => fun _ _ => 3
  | .charge i | .path i _ => set 3 i id
  | .count i | .copy i => set 3 i Nat.succ
  | .first i => set 3 i (constU 1)
  | .pair j i => bothFields j i (fun _ => id)
  | .scope => set 3 .a id

def basicInitial : Basic → B Nat
  | .path _ s => proj s
  | .scope => mark id
  | _ => fun _ _ => 3

def rowOps : Row m → Ops (Move m) (End M) Nat
  | .inl b => basicOps M b
  | .inr a => wordOps (layout M) (exam isData a) 0

theorem row_bad (r : Row m) : (rowOps M r).bad = 3 := by
  cases r with
  | inl b => cases b <;> rfl
  | inr => rfl

def rootValue (r : Row m) (k : Frame Nat → B Nat → Nat) : Nat :=
  match r with
  | .inl b => k (basicRoot b) (basicInitial b)
  | .inr a => bindMark (exam isData a) (layout M).initial
      (fun p g d s => k (frame g d s) (mark p)) id id Nat.succ

abbrev TreeBody := Body (Move m) (End M) Unit Unit

def reading (r : Row m) (t : TreeBody M) :=
  rootValue M r (fun p b => run (rowOps M r) (fun _ => p) (fun _ => b) void t)

def Passes (t : TreeBody M) := ∀ r ∈ rows m, reading M r t = 1

variable {M}

theorem accepted_of_passes {t : TreeBody M} (h : Passes M t) : Accepted M t := by
  have test (b : Basic) (v : among b) := h (.inl b) ((row_basic _).mpr v)
  refine ⟨⟨⟨spine_of_run t (test .spine trivial),?_,?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  · exact fun i => test (.charge i) trivial
  · exact fun i => test (.first i) trivial
  · exact fun i => test (.copy i) trivial
  · exact fun j i ne => test (.pair j i) ne
  · exact fun s => test (.path .a s) (.inl rfl)
  · exact fun s => test (.path .g s) (.inr rfl)
  · exact test .scope trivial
  · exact fun a => h (.inr a) (row_exam a)

theorem passes_of_witness {w : Program M Unit} (h : Accepted M (script () w)) :
    Passes M (script () w) := by
  obtain ⟨⟨⟨_,ch,f,c,p⟩,a,g,s⟩,q⟩ := h
  intro r ok
  cases r with
  | inr z => exact q z
  | inl z =>
    have valid := (row_basic _).mp ok
    cases z with
    | spine =>
      change run (spineOps _ _) _ _ _ (script () w) = 1
      rw [script_exec,exec_spine]
    | charge i => exact ch i
    | count i =>
      change run (count _ _ i) (fun _ => set 3 i Nat.succ) _ _ (script () w) = 1
      rw [script_exec,exec_count]
      simp [set]
    | first i => exact f i
    | copy i => exact c i
    | pair j i => exact p j i valid
    | path i side =>
      rw [among] at valid
      rcases valid with rfl|rfl
      · exact a side
      · exact g side
    | scope => exact s

end Matching.Adversary.Five
