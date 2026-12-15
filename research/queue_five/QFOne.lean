import QFTests

/-! # One name at each retained frame

The path lists, from outer to inner, the decisions to use or skip a
move. A retained move starts with its new letter. A skipped one
leaves just one older letter. -/

namespace Matching.Adversary.Five

variable {M E F T : Type} {j : Slot}

inductive Follows (i : Slot) :
    {X Y : Type} → Body M E X Y → X → List Bool → Prop where
  | stop {X Y : Type} {e : E} {u : Slot → Field M E X Y} {v : Ref M E X Y} {r : X}
      (ok : clean i (u i) [r]) : Follows i (.stop e u v) r []
  | skip {X Y : Type} {m : M} {u : Slot → Field M E X Y} {v : Bool → Ref M E X Y}
      {k : Body M E (Option X) (Bool ⊕ Y)} {r : X} {path : List Bool}
      (tail : Follows i k (some r) path) : Follows i (.move m u v k) r (false :: path)
  | keep {X Y : Type} {m : M} {u : Slot → Field M E X Y} {v : Bool → Ref M E X Y}
      {k : Body M E (Option X) (Bool ⊕ Y)} {r : X} {path : List Bool}
      (ok : clean i (u i) [r]) (tail : Follows i k none path) :
      Follows i (.move m u v k) r (true :: path)

structure GoodWord (i : Slot) (t : Body M E F T) (live : F → Bool)
    (p : F → Nat) (w : List F) : Prop where
  valid : ready live w
  lead : headWins p w
  reads : ∀ q, see (copy M E i) i q t = applyWord q w 0
  one : ∀ r, w = [r] → ∃ path, Follows i t r path

theorem split_none (w : List (Option F)) :
    (∃ l : List F, w = l.map some) ∨
    (∃ l : List F, ∃ s, w = l.map some ++ none :: s) := by
  induction w with
  | nil => exact .inl ⟨[],rfl⟩
  | cons f w ih =>
    cases f with
    | none => exact .inr ⟨[],w,rfl⟩
    | some r =>
      rcases ih with ⟨l,rfl⟩|⟨l,s,rfl⟩
      · exact .inl ⟨r::l,rfl⟩
      · exact .inr ⟨r::l,s,rfl⟩

theorem map_ready {b : Bool} {live : F → Bool} {l : List F}
    (h : ready (push b live) (l.map some)) : ready live l :=
  fun f hf => h (some f) (List.mem_map_of_mem hf)

theorem map_head {a : Nat} {p : F → Nat} {l : List F}
    (h : headWins (push a p) (l.map some)) : headWins p l := by
  cases l with
  | nil => simp [headWins] at h
  | cons f l =>
    obtain ⟨x,y,e,v⟩ := h
    cases e
    exact ⟨f,l,rfl,v⟩

@[simp] theorem apply_some {A : Type} (l : List F) (q : F → U A) (g : U A) (x : A) :
    applyWord (push g q) (l.map some) x = applyWord q l x := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [push, ih]

def insertWord (w : List F) : List (Option F) → List F
  | [] => []
  | none :: s => w ++ insertWord w s
  | some r :: s => r :: insertWord w s

theorem insert_apply {A : Type} (w : List F) (s : List (Option F)) (q : F → U A) (x : A) :
    applyWord (push (applyWord q w) q) s x = applyWord q (insertWord w s) x := by
  induction s with
  | nil => rfl
  | cons v s ih => cases v <;> simp [insertWord, push, ih]

theorem insert_ready {w : List F} {s : List (Option F)} {live : F → Bool} {b : Bool}
    (h : ready live w) (k : ready (push b live) s) : ready live (insertWord w s) := by
  induction s with
  | nil => exact fun _ a => False.elim (List.not_mem_nil a)
  | cons v s ih =>
    have k' := ih (fun f a => k f (List.mem_cons_of_mem _ a))
    intro r hr
    cases v with
    | none =>
      rw [insertWord,List.mem_append] at hr
      exact hr.elim (h r) (k' r)
    | some f =>
      rw [insertWord,List.mem_cons] at hr
      rcases hr with rfl|a
      · exact k (some r) (.head _)
      · exact k' r a

theorem insert_empty {w : List F} {s : List (Option F)}
    (h : w ≠ []) (k : insertWord w s = []) : s = [] := by
  cases s with
  | nil => rfl
  | cons v s => cases v <;> simp [insertWord, h] at k

theorem ready_cat {l s : List F} {live : F → Bool} :
    ready live (l ++ s) ↔ ready live l ∧ ready live s := by
  simp [ready, or_imp, forall_and]

theorem extend_head {p : F → Nat} {l s : List F}
    (h : headWins p l) : headWins p (l ++ s) := by
  obtain ⟨f,t,rfl,a⟩ := h
  exact ⟨f,t ++ s,rfl,a⟩

def on (i : Slot) (live : F → Bool) (u : Field M E F T) : Bool :=
  match record i u with
  | ⟨w,some none⟩ => w.all live
  | _ => false

theorem on_iff (i : Slot) (live : F → Bool) (u : Field M E F T) :
    on i live u = true ↔ usable i live u := by
  unfold on usable clean
  rcases record i u with ⟨w,_|(_|x)⟩
  · simp
  · simp [ready]
  · cases x

theorem strict_push (i : Slot) (u : Field M E F T) {p : F → U Nat} {live : F → Bool}
    (s : Strict p live) :
    Strict (push (trial (charge M E i) i p u) p) (push (on i live u) live) := by
  intro f x h
  cases f with
  | none =>
    have v := strict_field i s u x h
    exact ⟨(on_iff i live u).mpr v.1,v.2⟩
  | some r => exact s r x h

def seek (i : Slot) (p : F → Nat) (u : Field M E F T) :=
  trial (first M E i) i (fun f => constU (p f)) u 3

variable {m : M} {u : Slot → Field M E F T} {v : Bool → Ref M E F T}
variable {k : Body M E (Option F) (Bool ⊕ T)} {live : F → Bool} {p : F → Nat}

theorem skip_word {w : List F}
    (h : GoodWord j k (push (on j live (u j)) live) (push (seek j p (u j)) p)
      (w.map some)) :
    GoodWord j (.move m u v k) live p w where
  valid := map_ready h.valid
  lead := map_head h.lead
  reads := by
    intro q
    rw [copy_move, h.reads, apply_some]
  one := by
    rintro r rfl
    obtain ⟨path,g⟩ := h.one (some r) rfl
    exact ⟨false :: path,.skip g⟩

/-- In the reentry case the part before the first fresh name occurs
twice, then we read the word of the actual field argument. -/
theorem kept_word {l : List F} {s : List (Option F)}
    (h : GoodWord j k (push (on j live (u j)) live) (push (seek j p (u j)) p)
      (l.map some ++ none :: s)) :
    ∃ word, GoodWord j (.move m u v k) live p word := by
  have hv := ready_cat.mp h.valid
  have lead := h.lead
  have a := hv.2 none (.head _)
  obtain ⟨w,hw,valid⟩ := (on_iff j live (u j)).mp a
  have rl := map_ready hv.1
  have rs : ready live (insertWord w s) :=
    insert_ready (b := on j live (u j)) valid (fun r b => hv.2 r (.tail _ b))
  refine ⟨l ++ (l ++ (w ++ insertWord w s)),?_,?_,?_,?_⟩
  · exact ready_cat.mpr ⟨rl,ready_cat.mpr ⟨rl,ready_cat.mpr ⟨valid,rs⟩⟩⟩
  · cases l with
    | nil =>
      obtain ⟨f,t,e,j0⟩ := lead
      cases e
      simpa using extend_head (s := insertWord w s) (field_first j p hw j0)
    | cons f l =>
      obtain ⟨x,y,e,j0⟩ := lead
      cases e
      exact ⟨f,_,rfl,j0⟩
  · intro q
    rw [copy_move, h.reads, apply_append, apply_some, apply_cons, push, constU,
      h.reads, clean_copy j hw q, apply_append, apply_some, apply_cons, push, insert_apply]
    simp only [apply_append]
  · intro r er
    cases l with
    | cons f l =>
      have bound := congrArg List.length er
      simp only [List.length_append,List.length_cons,List.length_nil] at bound
      omega
    | nil =>
      obtain ⟨f,t,e,j0⟩ := lead
      cases e
      obtain ⟨x,y,rfl,_⟩ := field_first j p hw j0
      simp only [List.nil_append,List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at er
      have es := insert_empty (List.cons_ne_nil x y) er.2.2
      obtain ⟨rfl,rfl,_⟩ := er
      subst s
      obtain ⟨path,g⟩ := h.one none rfl
      exact ⟨true :: path,.keep hw g⟩

theorem spine_word (i : Slot) {t : Body M E F T} (h : Spine t)
    {q : F → U Nat} (hq : Strict q live)
    (c : see (charge M E i) i q t = 1)
    (f : see (first M E i) i (fun r => constU (p r)) t = 1) :
    ∃ w, GoodWord i t live p w := by
  induction h with
  | stop e u v =>
    change trial (charge M E i) i q (u i) 0 + 1 = 1 at c
    change trial (first M E i) i _ (u i) 3 = 1 at f
    obtain ⟨w,hw,valid⟩ := (strict_field i hq (u i) 0 (Nat.succ.inj c)).1
    refine ⟨w,valid,field_first i p hw f,?_,?_⟩
    · intro p
      exact congrFun (clean_copy i hw p) 0
    · rintro r rfl
      exact ⟨[],.stop hw⟩
  | @move X Y child m u v k ih =>
    rw [charge_move] at c
    rw [first_move] at f
    have a := strict_push i (u i) hq
    have r : see (first M E i) i (fun x => constU (push (seek i p (u i)) p x)) child = 1 := by
      have z : push (constU (trial (first M E i) i (fun r => constU (p r)) (u i) 3))
          (fun r => constU (p r)) = (fun x => constU (push (seek i p (u i)) p x)) := by
        funext x
        cases x <;> rfl
      rwa [z] at f
    obtain ⟨w,g⟩ := ih a c r
    rcases split_none w with ⟨l,rfl⟩|⟨l,s,rfl⟩
    · exact ⟨l,skip_word (u := u) g⟩
    · exact kept_word (u := u) g

theorem apply_succ (w : List F) (x : Nat) :
    applyWord (fun _ => Nat.succ) w x = x + w.length := by
  induction w with
  | nil => rfl
  | cons f w ih => rw [apply_cons,ih,List.length_cons]; omega

/-- Only Charge, First and Copy are needed for this step. -/
theorem one_field (i : Slot) {t : Body M E Unit T} (h : Spine t)
    (c : see (charge M E i) i (fun _ => id) t = 1)
    (f : see (first M E i) i (fun _ => constU 1) t = 1)
    (d : see (copy M E i) i (fun _ => Nat.succ) t = 1) :
    ∃ path, Follows i t () path := by
  have strict : Strict (F := Unit) (fun _ => id) (fun _ => true) :=
    fun _ _ a => ⟨rfl,a⟩
  obtain ⟨w,v⟩ := spine_word i (p := fun _ => 1) h strict c f
  rw [v.reads,apply_succ,Nat.zero_add] at d
  obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp d
  exact v.one () eq

end Matching.Adversary.Five
