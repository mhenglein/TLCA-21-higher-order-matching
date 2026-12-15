import QFScript

/-! # The controller equivalence in the language of ground long bodies -/

namespace Matching.Adversary.Five

variable {m : Nat} {M : Queue.Machine m} {T : Type}

theorem exec_spine (w : Program M T) (p : Frame Nat) (b : T → B Nat) :
    exec (spineOps _ _) p b w = 1 := by
  induction w generalizing p with
  | stop => rfl
  | move a s t k ih => exact ih _ _

theorem exec_charge (i : Slot) (w : Program M T) (p : Frame Nat) (b : T → B Nat) :
    exec (charge _ _ i) p b w = p i 0 + 1 := by
  induction w generalizing p with
  | stop => rfl
  | move a s t k ih => simp only [exec,charge] at *; simp only [ih,set,↓reduceIte]

theorem exec_count (i : Slot) (w : Program M T) (p : Frame Nat) (b : T → B Nat) :
    exec (count _ _ i) p b w = p i 0 := by
  induction w generalizing p with
  | stop => rfl
  | move a s t k ih => simp only [exec,count] at *; simp only [ih,set,↓reduceIte]

theorem exec_first (i : Slot) (w : Program M T) (p : Frame Nat) (b : T → B Nat) :
    exec (first _ _ i) p b w = p i 3 := by
  induction w generalizing p with
  | stop => rfl
  | move a s t k ih => simp only [exec,first] at *; simp only [ih,set,↓reduceIte,constU]

theorem exec_copy (i : Slot) (w : Program M T) (p : Frame Nat) (b : T → B Nat) :
    exec (copy _ _ i) p b w = p i 0 := by
  induction w generalizing p with
  | stop => rfl
  | move a s t k ih =>
    simp only [exec,copy,copyOp] at *
    simp only [ih,set,↓reduceIte,constU]

theorem exec_pair (j i : Slot) (ne : i ≠ j) (w : Program M T) (p : Frame Nat)
    (b : T → B Nat) : exec (pair _ _ j i) p b w = p j (p i 1) := by
  induction w generalizing p with
  | stop => rfl
  | move a s t k ih =>
    simp only [exec,pair] at *
    rw [ih]
    simp only [ih]
    simp only [set,ite_eq_right ne,↓reduceIte,constU]

theorem exec_path (i : Slot) (side : Bool) (w : Program M T) (p : Frame Nat) :
    exec (pathOps _ Move.get i side) p (fun _ => proj side) w = p i 0 + 1 := by
  induction w generalizing p with
  | stop => cases side <;> rfl
  | @move Y a s t k ih =>
    have tags : Sum.elim (fun _ : Bool => proj side (A := Nat))
        (fun _ : Y => proj side) = (fun _ => proj side) := by
      funext y
      cases y <;> rfl
    simp only [exec,pathOps] at *
    rw [tags,ih]
    cases side <;> cases h : a.get <;> simp [set,checks,tests,proj]

theorem scope_off (w : Program M T) (p : Frame Nat) (b : T → B Nat) (z : Nat)
    (h : p .a = constU z) : exec (scopeOps _ Move.get) p b w = z := by
  induction w generalizing p with
  | stop => simp [exec,scopeOps,h,constU]
  | move a s t k ih =>
    rw [exec]
    apply ih
    simp [set,h,constU]

theorem exec_scope {ρ : T → Option Nat} {n : Nat} {w : Program M T} {plan : Trace M}
    (h : Fits ρ n w plan) (p : Frame Nat) :
    exec (scopeOps _ Move.get) p (neutral ρ) w = p .a 1 := by
  induction h generalizing p with
  | stop c => simp [exec,scopeOps,neutral,paint,c,mark]
  | @move Y a ρ n i s t k r plan st other tail ih =>
    have g := ih (set 3 .a id)
    rw [neutral_grow] at g
    have value (z : Nat) :
        exec (scopeOps _ Move.get) (set 3 .a (constU z)) (Sum.elim (black 3) (neutral ρ)) k = z :=
      scope_off k _ _ z rfl
    simp only [exec,scopeOps] at g value ⊢
    rw [value,g]
    cases h : a.get with
    | false => simp [checks,tests,proj,neutral,paint,st,mark,set]
    | true =>
      rw [ite_eq_left h] at other
      obtain ⟨j,_,data⟩ := other
      simp [checks,tests,proj,neutral,paint,st,data,mark,set]

theorem witness_structure {w : Program M Unit} {plan : Trace M}
    (h : Fits initial 1 w plan) :
    Structural (layout M).get (script () w) := by
  have spine : Spine (script () w) := by
    apply spine_of_run
    rw [script_exec,exec_spine]
  refine ⟨⟨spine,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i
    simp [see,script_exec,exec_charge,place,set]
  · intro i
    simp [see,script_exec,exec_first,place,set,constU]
  · intro i
    simp [see,script_exec,exec_copy,place,set]
  · intro j i e
    simp [roundPair,script_exec,exec_pair _ _ e,startPair,bothFields,e,set]
  · intro s
    change lane Move.get s .a _ _ _ = 1
    simp [lane,script_exec,exec_path,place,set]
  · intro s
    change lane Move.get s .g _ _ _ = 1
    simp [lane,script_exec,exec_path,place,set]
  · change observe Move.get _ _ _ = 1
    rw [observe,script_exec,exec_scope h]
    rfl

def logProgram (M : Queue.Machine m) (l : Source.Log) (ok : ValidLog M l) :
    Program M Unit :=
  byLog M l M.start false false () [] ok.1

theorem witness_of_log {l : Source.Log} (ok : ValidLog M l) :
    ∃ p : Trace M, Fits initial 1 (logProgram M l ok) p ∧
      logOf p = l ∧ Accepted M (script () (logProgram M l ok)) := by
  obtain ⟨p,fit,eq,st,d⟩ := log_plan (M := M) l M.start false false () []
    ok.1 ok.2 .nil (ρ := initial) (i := 0) 1 rfl rfl
  have a := (initial_ledger M p).mpr ⟨st,d⟩
  have v := presents_scoped (fit_presents fit ()) (fun _ _ q => by cases q; decide)
  refine ⟨p,fit,eq,witness_structure fit,?_⟩
  intro z
  unfold logProgram
  rw [row_score _ _ (fit_presents fit ()),times_succ,Nat.zero_add]
  exact pass_of_balance (scoped_ledger (layout M) v) a z

theorem witness_body (h : Queue.acceptsQueue M) :
    ∃ (w : Program M Unit) (plan : Trace M),
      Fits initial 1 w plan ∧ Accepted M (script () w) := by
  obtain ⟨l,valid⟩ := (Source.runs_log M M.start []).mp h
  obtain ⟨p,fit,_,ok⟩ := witness_of_log (M := M) (l := l) valid
  exact ⟨_,p,fit,ok⟩

theorem body_equivalence (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ ∃ t, Accepted M t :=
  ⟨fun h => by
    obtain ⟨w,_,_,a⟩ := witness_body h
    exact ⟨script () w,a⟩,
   fun ⟨_,h⟩ => controller_of_body h⟩

end Matching.Adversary.Five
