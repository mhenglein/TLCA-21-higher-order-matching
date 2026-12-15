import QFScope

/-! # A plan of scoped lists from all of the structural probes -/

namespace Matching.Adversary.Five

inductive Plan (M E : Type) where
  | stop (e : E) (w : List Nat)
  | move (m : M) (left right : List Nat) (k : Plan M E)

variable {M E F T : Type} {get : M → Bool}

def Earlier (n : Nat) (w : List Nat) := w ≠ [] ∧ ∀ i ∈ w, i < n

def Scoped (get : M → Bool) (n : Nat) : Plan M E → Prop
  | .stop _ w => Earlier n w
  | .move m l r k =>
    Earlier n l ∧ (if get m then Earlier n r else r = []) ∧
    Scoped get (n + width (get m)) k

inductive Presents (get : M → Bool) : {X Y : Type} →
    Body M E X Y → X → (Y → Option Nat) → Nat → Plan M E → Prop where
  | stop {X Y : Type} {e : E} {u : Slot → Field M E X Y} {v : Ref M E X Y} {f : X}
      {ρ : Y → Option Nat} {n w}
      (fields : ∀ i, Literal i (u i) f) (ref : Reads ρ v w) :
      Presents get (.stop e u v) f ρ n (.stop e w)
  | skip {X Y : Type} {m : M} {u : Slot → Field M E X Y} {v : Bool → Ref M E X Y}
      {k : Body M E (Option X) (Bool ⊕ Y)} {f : X} {ρ : Y → Option Nat} {n plan}
      (tail : Presents get k (some f) (erase ρ) n plan) :
      Presents get (.move m u v k) f ρ n plan
  | keep {X Y : Type} {m : M} {u : Slot → Field M E X Y} {v : Bool → Ref M E X Y}
      {k : Body M E (Option X) (Bool ⊕ Y)} {f : X} {ρ : Y → Option Nat} {n plan l r}
      (fields : ∀ i, Literal i (u i) f) (refs : Maps ρ (get m) v l r)
      (tail : Presents get k none (grow ρ n (get m)) (n + width (get m)) plan) :
      Presents get (.move m u v k) f ρ n (.move m l r plan)

theorem presents_scoped {t : Body M E F T} {f : F} {ρ : T → Option Nat}
    {n : Nat} {p : Plan M E} (h : Presents get t f ρ n p) (b : Bounded ρ n) :
    Scoped get n p := by
  induction h with
  | stop _ w => exact ⟨w.2,uses_bound w.1 b⟩
  | skip _ ih => exact ih (erase_bound b)
  | @keep X Y m u v k f ρ n plan l r _ h _ ih =>
    rw [Scoped]
    refine ⟨⟨h.1.2,uses_bound h.1.1 b⟩,?_,ih (grow_bound b _)⟩
    have s := h.2
    split <;> rename_i e
    · rw [ite_eq_left e] at s
      exact ⟨s.2,uses_bound s.1 b⟩
    · rwa [ite_eq_right e] at s

def observe (get : M → Bool) (p : F → Frame Nat) (ρ : T → Option Nat) (t : Body M E F T) :=
  run (scopeOps E get) p (neutral ρ) void t

def Witness (get : M → Bool) (t : Body M E F T) (f : F) (ρ : T → Option Nat) (n : Nat) :=
  ∃ x, (∀ p, observe get p ρ t = p f .a x) ∧ (x = 1 → ∃ v, Presents get t f ρ n v)

theorem neutral_erase (ρ : T → Option Nat) :
    neutral (erase ρ) = Sum.elim (black 3) (neutral ρ) := paint_erase _ _

theorem neutral_grow (ρ : T → Option Nat) (n : Nat) (g : Bool) :
    neutral (grow ρ n g) = Sum.elim (newTags g id id) (neutral ρ) := paint_grow _ _ _ _

theorem scope_move (get : M → Bool) (p : F → Frame Nat) (ρ : T → Option Nat)
    (n : Nat) (m : M) (u v) (k : Body M E (Option F) (Bool ⊕ T)) :
    observe get p ρ (.move m u v k) =
      observe get
        (push (set 3 .a (constU (atField (scopeOps E get) p (neutral ρ) (u .a)
          (checks false (get m) (evalRefs get p ρ v)
            (observe get (push (set 3 .a id) p) (grow ρ n (get m)) k))))) p)
        (erase ρ) k := by
  unfold observe
  rw [run,neutral_erase,neutral_grow]
  rfl

theorem scope_result (get : M → Bool) {t : Body M E F T} {r : F} {path : List Bool}
    (sp : Spine t) (h : Aligned t r path) (a : ∀ s, Checked get s t path)
    (ρ : T → Option Nat) (n : Nat) :
    Witness get t r ρ n := by
  induction sp generalizing path n with
  | @stop X Y e u v =>
    have d := stop_aligned h
    have g := h .a
    cases g
    have ref (s : Bool) : Goes s v (.inl s) := by
      cases a s with
      | stop e => exact e
    have z (p : X → Frame Nat) :
        observe get p ρ (.stop e u v) = p r .a (refScope get p ρ v 1 3) := by
      unfold observe
      rw [run,reads_frame d _ (shield_enters (scope_shield get))]
      rfl
    rcases ref_scope get ρ v ref with ⟨w,g⟩|b
    · refine ⟨1,fun p => ?_,fun _ => ⟨_,.stop d g⟩⟩
      rw [z,read_scope g]
    · exact ⟨3,fun p => by rw [z,b],fun e => by cases e⟩
  | @move X Y k m u v sp ih =>
    cases path with
    | nil => cases h .a
    | cons b path =>
      cases b with
      | false =>
        have pass (s) : Checked get s k path := by
          cases a s with
          | skip e => exact e
        obtain ⟨x,eq,ok⟩ := ih (skip_aligned h) pass (erase ρ) n
        refine ⟨x,fun p => ?_,?_⟩
        · rw [scope_move get p ρ n,eq]
          rfl
        · intro e
          obtain ⟨w,b⟩ := ok e
          exact ⟨w,.skip b⟩
      | true =>
        have pass (s) : watched s (get m) v ∧ Checked get s k path := by
          cases a s with
          | keep e t => exact ⟨e,t⟩
        obtain ⟨d,e⟩ := keep_aligned h
        obtain ⟨_,gate,_⟩ := ih e (fun s => (pass s).2) (erase ρ) n
        obtain ⟨x,eq,ok⟩ := ih e (fun s => (pass s).2) (grow ρ n (get m)) (n + width (get m))
        have reenter (p : X → Frame Nat) :
            observe get p ρ (.move m u v k) =
            p r .a (checks false (get m) (evalRefs get p ρ v) x) := by
          rw [scope_move get p ρ n,gate,eq]
          simp only [push,set,↓reduceIte,constU,id_eq]
          exact d .a _ (shield_enters (scope_shield get)) p (neutral ρ)
            (push (checks false (get m) (evalRefs get p ρ v) x) void)
        rcases refs_scope get ρ (get m) v (fun s => (pass s).1) with ⟨l,t,r0,z⟩|b
        · refine ⟨x,fun p => by rw [reenter,z],?_⟩
          intro h
          obtain ⟨w,b⟩ := ok h
          exact ⟨_,.keep d r0 b⟩
        · exact ⟨3,fun p => by rw [reenter,b],fun e => by cases e⟩

def initial : Unit → Option Nat := fun _ => some 0
def startScope : Unit → Frame Nat := fun _ => set 3 .a id

def Structural (get : M → Bool) (t : Body M E Unit Unit) :=
  Proper t ∧
  (∀ s, lane get s .a (fun _ => id) void t = 1) ∧
  (∀ s, lane get s .g (fun _ => id) void t = 1) ∧
  observe get startScope initial t = 1

theorem extract_plan {t : Body M E Unit Unit} (h : Structural get t) :
    ∃ plan, Presents get t () initial 1 plan ∧ Scoped get 1 plan := by
  obtain ⟨d,a,g,b⟩ := h
  obtain ⟨path,p⟩ := common_path d
  have paths (s) := path_result get s d.1 p (a s) (g s)
  obtain ⟨x,e,f⟩ := scope_result get d.1 p paths initial 1
  rw [e] at b
  obtain ⟨plan,u⟩ := f b
  exact ⟨plan,u,presents_scoped u (fun _ _ q => by cases q; decide)⟩

end Matching.Adversary.Five
