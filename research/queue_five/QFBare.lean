import QFOne

/-! # Detect local variables inside an apparent field

Before the first local i-letter the pair runs a bare path. A local
i-letter is given a failing value on entry, since j is tested first.
Even if a subsequent call would reset to a captured endpoint, this
failure bounds the prefix that can be read.
-/

namespace Matching.Adversary.Five

variable {M E A F T Z : Type}

def Enters (o : Ops M E A) :=
  ∀ m u v k, ∃ f b, o.move m u v k = k f b

def Bare (i : Slot) (t : Node M E F T Z) (w : List F) (y : Z) :=
  ∀ {A : Type} (o : Ops M E A), Enters o → ∀ p b z,
    run o p b z t = applyWord (fun r => p r i) w (z y)

def Literal (i : Slot) (u : Field M E F T) (r : F) := Bare i u [r] none

def Burnt (j i : Slot) (t : Node M E F T Z) (w : List F) :=
  ∀ p b z, run (pair M E j i) p b z t = applyWord (fun r => p r i) w 3

def Starts (j i : Slot) (t : Node M E F T Z) (w : List F) :=
  ∀ p b z, ∃ n, run (pair M E j i) p b z t = applyWord (fun r => p r i) w n

inductive Walk (j i : Slot) (t : Node M E F T Z) : Flow F Z → Prop where
  | direct (w y) (p : Bare i t w y) : Walk j i t ⟨w, some y⟩
  | cut (w l h) (p : Burnt j i t w) : Walk j i t ⟨w ++ l, h⟩
  | lost (w) (p : Starts j i t w) : Walk j i t ⟨w, none⟩

theorem pair_enters (j i : Slot) : Enters (pair M E j i) :=
  fun _ _ _ _ => ⟨_,_,rfl⟩

theorem bare_starts {j i : Slot} {t : Node M E F T Z} {w : List F} {y : Z}
    (h : Bare i t w y) : Starts j i t w :=
  fun p b z => ⟨z y,h _ (pair_enters _ _) p b z⟩

theorem burnt_starts {j i : Slot} {t : Node M E F T Z} {w : List F}
    (h : Burnt j i t w) : Starts j i t w :=
  fun p b z => ⟨3,h p b z⟩

theorem starts_nil (j i : Slot) (t : Node M E F T Z) : Starts j i t [] :=
  fun _ _ _ => ⟨_,rfl⟩

theorem field_walk (j i : Slot) (r : F) (t : Node M E F T Z) {a : Flow F Z}
    (h : Walk j i t a) : Walk j i (.field i r t) (prepend r a) := by
  cases h with
  | direct w y p =>
    apply Walk.direct (r :: w) y
    intro A o g f b z
    rw [run,p o g,apply_cons]
  | cut w l h p =>
    apply Walk.cut (r :: w) l h
    intro f b z
    rw [run,p f b z,apply_cons]
  | lost w p =>
    apply Walk.lost (r :: w)
    intro f b z
    obtain ⟨n,e⟩ := p f b z
    exact ⟨n,by rw [run,e,apply_cons]⟩

variable {m : M} {u : Slot → Node M E F T (Option Z)}
variable {v : Bool → Node M E F T (Bool ⊕ Z)}
variable {k : Node M E (Option F) (Bool ⊕ T) Z} {j i : Slot}

theorem move_bare {w : List F} {y : Z}
    (h : Bare i k (w.map some) y) : Bare i (.move m u v k) w y := by
  intro A o ok p b z
  rw [run]
  obtain ⟨f,q,e⟩ := ok m (fun l x => run o p b (push x z) (u l))
    (fun a l r => run o p b (two l r z) (v a))
    (fun a q => run o (push a p) (Sum.elim q b) z k)
  rw [e,h o ok]
  simp only [applyWord,List.foldr_map,push]

theorem pair_step (ji : i ≠ j) (m : M) (u v) (k : Node M E (Option F) (Bool ⊕ T) Z)
    (p b z) :
    ∃ a q, a i = constU 3 ∧
      run (pair M E j i) p b z (.move m u v k) =
      run (pair M E j i) (push a p) (Sum.elim q b) z k := by
  rw [run]
  refine ⟨_,_,?_,rfl⟩
  simp [set,ji]

theorem move_burnt (ji : i ≠ j) {w : List F}
    (h : Burnt j i k (w.map some)) : Burnt j i (.move m u v k) w := by
  intro p b z
  obtain ⟨a,q,_,e⟩ := pair_step ji m u v k p b z
  rw [e,h]
  simp only [applyWord,List.foldr_map,push]

theorem move_starts (ji : i ≠ j) {w : List F}
    (h : Starts j i k (w.map some)) : Starts j i (.move m u v k) w := by
  intro p b z
  obtain ⟨a,q,_,e⟩ := pair_step ji m u v k p b z
  obtain ⟨n,hn⟩ := h (push a p) (Sum.elim q b) z
  refine ⟨n,?_⟩
  rw [e,hn]
  simp only [applyWord,List.foldr_map,push]

theorem move_local (ji : i ≠ j) {w : List F} {l : List (Option F)}
    (h : Starts j i k (w.map some ++ none :: l)) :
    Burnt j i (.move m u v k) w := by
  intro p b z
  obtain ⟨a,q,hi,e⟩ := pair_step ji m u v k p b z
  obtain ⟨n,hn⟩ := h (push a p) (Sum.elim q b) z
  rw [e,hn,apply_append,apply_cons]
  simp only [applyWord,List.foldr_map,push,hi,constU]

theorem record_move (i : Slot) (m : M) (u v) (k : Node M E (Option F) (Bool ⊕ T) Z) :
    ∃ x, record i (.move m u v k) =
      read failed (push (constU x) prepend) arrive (record i k) := by
  simp only [read_record]
  unfold record
  rw [run]
  simp only [copyOp, push_set, black_extend]
  exact ⟨_,rfl⟩

theorem prepend_all (w : List F) (x : Flow F Z) :
    applyWord prepend w x = ⟨w ++ x.letters,x.tip⟩ := by
  induction w with
  | nil => rfl
  | cons f w ih => rw [apply_cons,ih]; rfl

theorem cut_flow (w : List F) (l : List (Option F)) (h : Option Z) (x : Flow F Z) :
    read failed (push (constU x) prepend) arrive ⟨w.map some ++ none :: l,h⟩ =
      ⟨w ++ x.letters,x.tip⟩ := by
  simp [read,apply_some,push,constU,prepend_all]

theorem move_walk (ji : i ≠ j) (x : Flow F Z) {r : Flow (Option F) Z}
    (h : Walk j i k r) :
    Walk j i (.move m u v k) (read failed (push (constU x) prepend) arrive r) := by
  cases h with
  | direct w y hw =>
    rcases split_none w with ⟨l,rfl⟩|⟨l,s,rfl⟩
    · simp only [read,apply_some,prepend_all,Option.elim,arrive,List.append_nil]
      exact .direct l y (move_bare hw)
    · rw [cut_flow]
      exact .cut l _ _ (move_local ji (bare_starts hw))
  | cut w l tip hw =>
    rcases split_none w with ⟨p,rfl⟩|⟨p,s,rfl⟩
    · simp only [read,apply_append,apply_some,prepend_all]
      exact .cut p _ _ (move_burnt ji hw)
    · rw [List.append_assoc,List.cons_append,cut_flow]
      exact .cut p _ _ (move_local ji (burnt_starts hw))
  | lost w hw =>
    rcases split_none w with ⟨l,rfl⟩|⟨l,s,rfl⟩
    · simp only [read,apply_some,prepend_all,Option.elim,failed,List.append_nil]
      exact .lost l (move_starts ji hw)
    · rw [cut_flow]
      exact .cut l _ _ (move_local ji hw)

theorem walk (ji : i ≠ j) (t : Node M E F T Z) : Walk j i t (record i t) := by
  induction t with
  | dead => exact .lost [] (starts_nil _ _ _)
  | point y => exact .direct [] y (fun _ _ _ _ _ => rfl)
  | field l f t ih =>
    by_cases h : l = i
    · subst l
      have a : record i (.field i f t) = prepend f (record i t) := by
        simp [record, run, place, set]
      rw [a]
      exact field_walk j i f t ih
    · have a : record i (.field l f t) = failed := by
        simp [record, run, place, set, h,constU]
      rw [a]
      exact .lost [] (starts_nil _ _ _)
  | tag => exact .lost [] (starts_nil _ _ _)
  | stop => exact .lost [] (starts_nil _ _ _)
  | move m u v k _ _ ih =>
    obtain ⟨x,h⟩ := record_move i m u v k
    rw [h]
    exact move_walk ji x ih

theorem cut_single {r : F} {t : Field M E F T} (ji : i ≠ j)
    (h : clean i t [r]) :
    Literal i t r ∨ Burnt j i t [] ∨ Burnt j i t [r] := by
  have hw := walk ji t
  unfold clean at h
  rw [h] at hw
  generalize he : (⟨[r],some none⟩ : Flow F (Option Empty)) = v at hw
  cases hw with
  | direct w y d => cases he; exact .inl d
  | cut w l y d =>
    cases w with
    | nil => exact .inr (.inl d)
    | cons f w =>
      simp at he
      obtain ⟨⟨rfl,rfl,_⟩,_⟩ := he
      exact .inr (.inr d)
  | lost => cases he

end Matching.Adversary.Five
