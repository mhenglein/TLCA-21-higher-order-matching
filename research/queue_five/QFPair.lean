import QFBare

/-! # Two fields have to retain the same steps -/

namespace Matching.Adversary.Five

variable {M E F T : Type} {j i : Slot}

inductive Direct (i : Slot) :
    {X Y : Type} → Body M E X Y → X → List Bool → Prop where
  | stop {X Y : Type} {e : E} {u : Slot → Field M E X Y} {v : Ref M E X Y} {r : X}
      (ok : Literal i (u i) r) : Direct i (.stop e u v) r []
  | skip {X Y : Type} {m : M} {u : Slot → Field M E X Y} {v : Bool → Ref M E X Y}
      {k : Body M E (Option X) (Bool ⊕ Y)} {r : X} {path : List Bool}
      (tail : Direct i k (some r) path) : Direct i (.move m u v k) r (false :: path)
  | keep {X Y : Type} {m : M} {u : Slot → Field M E X Y} {v : Bool → Ref M E X Y}
      {k : Body M E (Option X) (Bool ⊕ Y)} {r : X} {path : List Bool}
      (ok : Literal i (u i) r) (tail : Direct i k none path) :
      Direct i (.move m u v k) r (true :: path)

def Includes : List Bool → List Bool → Prop
  | [],[] => True
  | x :: xs,y :: ys => (y = true → x = true) ∧ Includes xs ys
  | _,_ => False

theorem same_path {p q : List Bool} (h : Includes p q) (k : Includes q p) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [Includes]
  | cons x p ih =>
    cases q with
    | nil => cases h
    | cons y q =>
      rw [Includes] at h k
      rw [ih h.2 k.2]
      cases x <;> cases y <;> simp_all

def bothFields (j i : Slot) (u : Frame Nat) : Frame Nat :=
  fun l => if l = j then u j else set 3 i (u i) l

def roundPair (j i : Slot) (t : Body M E F T) (p : F → Frame Nat) (b : T → B Nat) :=
  run (pair M E j i) p b void t

theorem pair_move (j i : Slot) (m : M) (u v) (k : Body M E (Option F) (Bool ⊕ T))
    (p b) :
    roundPair j i (.move m u v k) p b =
      roundPair j i k (push (set 3 j (constU
        (roundPair j i k (push (bothFields j i (fun l =>
          atField (pair M E j i) p b (u l))) p) (Sum.elim (black 3) b)))) p)
        (Sum.elim (black 3) b) := rfl

theorem left_field {u : Field M E F T} {r : F} (i : Slot)
    (h : clean j u [r]) (p b) : atField (pair M E j i) p b u = p r j := by
  funext x
  exact predicted j (pair_oracle j i) h p b x

theorem right_field {u : Field M E F T} {r : F} (j : Slot)
    (h : Literal i u r) (p b) : atField (pair M E j i) p b u = p r i := by
  funext x
  exact h _ (pair_enters j i) p b (push x void)

theorem right_burnt {u : Field M E F T} {l : List F}
    (h : Burnt j i u l) (p b x) :
    atField (pair M E j i) p b u x = applyWord (fun r => p r i) l 3 :=
  h p b (push x void)

def Verdict (j i : Slot) (t : Body M E F T) (r s : F) (x y : List Bool) :=
  (Includes x y ∧ Direct i t s y ∧
    ∀ p b, roundPair j i t p b = p r j (p s i 1)) ∨
  (∀ p b, roundPair j i t p b = p r j 3) ∨
  (∀ p b, roundPair j i t p b = p r j (p s i 3))

theorem compare_fields (ne : i ≠ j) {t : Body M E F T} {r s : F} {x y : List Bool}
    (left : Follows j t r x) (right : Follows i t s y) :
    Verdict j i t r s x y := by
  induction right generalizing x with
  | @stop X Y e u v s ok =>
    cases left with
    | stop g =>
      have endeq (p b) : roundPair j i (.stop e u v) p b =
          atField (pair M E j i) p b (u j) (atField (pair M E j i) p b (u i) 1) := rfl
      rcases cut_single ne ok with a|a|a
      · exact .inl ⟨trivial,.stop a,fun p b => by
          rw [endeq,left_field i g,right_field j a]⟩
      · exact .inr (.inl (fun p b => by rw [endeq,left_field i g,right_burnt a,apply_nil]))
      · exact .inr (.inr (fun p b => by
          rw [endeq,left_field i g,right_burnt a,apply_cons,apply_nil]))
  | @skip X Y m u v k s path tail ih =>
    cases left with
    | skip g =>
      rcases ih g with ⟨incl,d,z⟩|z|z
      · exact .inl ⟨⟨id,incl⟩,.skip d,fun p b => by rw [pair_move,z]; rfl⟩
      · exact .inr (.inl (fun p b => by rw [pair_move,z]; rfl))
      · exact .inr (.inr (fun p b => by rw [pair_move,z]; rfl))
    | keep l g =>
      rcases ih g with ⟨incl,d,z⟩|z|z
      · refine .inl ⟨⟨by simp,incl⟩,.skip d,?_⟩
        intro p b
        rw [pair_move,z]
        simp only [push,set,↓reduceIte,constU,z,bothFields,left_field i l]
      · refine .inr (.inl ?_)
        intro p b
        rw [pair_move,z]
        simp only [push,set,↓reduceIte,constU,z,bothFields,left_field i l]
      · refine .inr (.inr ?_)
        intro p b
        rw [pair_move,z]
        simp only [push,set,↓reduceIte,constU,z,bothFields,left_field i l]
  | @keep X Y m u v k s path ok tail ih =>
    cases left with
    | skip g =>
      refine .inr (.inl ?_)
      intro p b
      rcases ih g with ⟨_,_,z⟩|z|z <;>
        simp only [pair_move,z,push,set,ite_eq_right ne,constU]
    | keep l g =>
      rcases ih g with ⟨incl,d,z⟩|z|z
      · rcases cut_single ne ok with a|a|a
        · refine .inl ⟨⟨id,incl⟩,.keep a d,?_⟩
          intro p b
          simp only [pair_move,z,push,set,ite_eq_right ne,↓reduceIte,constU,
            bothFields,left_field i l,right_field j a]
        · refine .inr (.inl ?_)
          intro p b
          simp only [pair_move,z,push,set,ite_eq_right ne,↓reduceIte,constU,
            bothFields,left_field i l,right_burnt a,apply_nil]
        · refine .inr (.inr ?_)
          intro p b
          simp only [pair_move,z,push,set,ite_eq_right ne,↓reduceIte,constU,
            bothFields,left_field i l,right_burnt a,apply_nil,apply_cons]
      · refine .inr (.inl ?_)
        intro p b
        simp only [pair_move,z,push,set,↓reduceIte,constU,bothFields,left_field i l]
      · rcases cut_single ne ok with a|a|a
        · refine .inr (.inr ?_)
          intro p b
          simp only [pair_move,z,push,set,ite_eq_right ne,↓reduceIte,constU,
            bothFields,left_field i l,right_field j a]
        · refine .inr (.inl ?_)
          intro p b
          simp only [pair_move,z,push,set,ite_eq_right ne,↓reduceIte,constU,
            bothFields,left_field i l,right_burnt a,apply_nil]
        · refine .inr (.inr ?_)
          intro p b
          simp only [pair_move,z,push,set,ite_eq_right ne,↓reduceIte,constU,
            bothFields,left_field i l,right_burnt a,apply_nil,apply_cons]

def startPair (j i : Slot) : Unit → Frame Nat :=
  fun _ => bothFields j i (fun _ => id)

theorem pair_ok {t : Body M E Unit T} {x y : List Bool} (ne : i ≠ j)
    (left : Follows j t () x) (right : Follows i t () y)
    (h : roundPair j i t (startPair j i) (black 3) = 1) :
    Includes x y ∧ Direct i t () y := by
  rcases compare_fields ne left right with ⟨v,d,_⟩|z|z
  · exact ⟨v,d⟩
  · simp [z,startPair,bothFields] at h
  · simp [z,startPair,bothFields,ne,set] at h

def Proper (t : Body M E Unit T) :=
  Spine t ∧
  (∀ i, see (charge M E i) i (fun _ => id) t = 1) ∧
  (∀ i, see (first M E i) i (fun _ => constU 1) t = 1) ∧
  (∀ i, see (copy M E i) i (fun _ => Nat.succ) t = 1) ∧
  (∀ j i, i ≠ j → roundPair j i t (startPair j i) (black 3) = 1)

def Aligned (t : Body M E F T) (r : F) (path : List Bool) :=
  ∀ i, Direct i t r path

theorem common_path {t : Body M E Unit T} (h : Proper t) :
    ∃ path, Aligned t () path := by
  obtain ⟨s,c,f,d,g⟩ := h
  have follows (i) := one_field i s (c i) (f i) (d i)
  obtain ⟨x,ea⟩ := follows .a
  refine ⟨x,?_⟩
  intro i
  by_cases hi : i = .a
  · subst i
    obtain ⟨y,eg⟩ := follows .g
    exact (pair_ok (by decide) eg ea (g _ _ (by decide))).2
  · obtain ⟨y,ey⟩ := follows i
    have l := pair_ok hi ea ey (g _ _ hi)
    have r := pair_ok (Ne.symm hi) ey ea (g _ _ (Ne.symm hi))
    rw [same_path l.1 r.1]
    exact l.2

theorem stop_aligned {e : E} {u : Slot → Field M E F T} {v : Ref M E F T}
    {r : F} {path : List Bool} (h : Aligned (.stop e u v) r path) :
    ∀ i, Literal i (u i) r := by
  intro i
  cases h i with
  | stop a => exact a

theorem skip_aligned {m : M} {u : Slot → Field M E F T} {v : Bool → Ref M E F T}
    {k : Body M E (Option F) (Bool ⊕ T)} {r : F} {path : List Bool}
    (h : Aligned (.move m u v k) r (false :: path)) :
    Aligned k (some r) path := by
  intro i
  cases h i with
  | skip g => exact g

theorem keep_aligned {m : M} {u : Slot → Field M E F T} {v : Bool → Ref M E F T}
    {k : Body M E (Option F) (Bool ⊕ T)} {r : F} {path : List Bool}
    (h : Aligned (.move m u v k) r (true :: path)) :
    (∀ i, Literal i (u i) r) ∧ Aligned k none path := by
  constructor <;> intro i <;> cases h i with
  | keep a g => first | exact a | exact g

theorem reads_frame {A : Type} {u : Slot → Field M E F T} {r : F}
    (h : ∀ i, Literal i (u i) r) (o : Ops M E A) (ho : Enters o) (p b) :
    (fun i x => run o p b (push x void) (u i)) = p r := by
  funext i x
  exact h i o ho p b (push x void)

end Matching.Adversary.Five
