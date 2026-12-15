import QFCompare

/-! # Inspect a unary argument without assuming it preserves its input

Only one slot j is symbolic. Words carry their ground end explicitly.
The failure case makes no prediction about the result in a pair row.
-/

namespace Matching.Adversary.Five

variable {M E A F T Z : Type}

def applyWord (p : F → U A) (w : List F) (x : A) := w.foldr p x

@[simp] theorem apply_nil (p : F → U A) (x : A) : applyWord p [] x = x := rfl
@[simp] theorem apply_cons (p : F → U A) (f : F) (w : List F) (x : A) :
    applyWord p (f :: w) x = p f (applyWord p w x) := rfl
@[simp] theorem apply_append (p : F → U A) (l r : List F) (x : A) :
    applyWord p (l ++ r) x = applyWord p l (applyWord p r x) := by
  simp [applyWord]

structure Flow (F Z : Type) where
  letters : List F
  tip : Option Z

def failed : Flow F Z := ⟨[], none⟩
def arrive (z : Z) : Flow F Z := ⟨[], some z⟩
def prepend (f : F) (w : Flow F Z) : Flow F Z := ⟨f :: w.letters, w.tip⟩

def record (j : Slot) (t : Node M E F T Z) : Flow F Z :=
  run (copyOp M E j failed) (place failed j prepend) (black failed) arrive t

def clean (j : Slot) (u : Field M E F T) (w : List F) :=
  record j u = ⟨w, some none⟩

def read (d : A) (p : F → U A) (z : Z → A) (w : Flow F Z) :=
  applyWord p w.letters (w.tip.elim d z)

theorem copyOp_respects {A' : Type} {R : A → A' → Prop} {d : A} {d' : A'}
    (M E : Type) (j : Slot) (h : R d d') :
    Respect R (copyOp M E j d) (copyOp M E j d') where
  fail := h
  stop := fun _ _ _ _ _ _ _ => h
  move := by
    intro m u u' v v' k k' hu hv hk
    apply hk _ (tagged_black h)
    apply fields_set h
    exact fun _ _ _ => hk (fields_set h (hu j)) (tagged_black h)

theorem read_record (j : Slot) (t : Node M E F T Z)
    (d : A) (p : F → U A) (z : Z → A) :
    read d p z (record j t) =
      run (copyOp M E j d) (place d j p) (black d) z t := by
  let R : Flow F Z → A → Prop := fun v y => read d p z v = y
  have h : R failed d := rfl
  apply transfer (copyOp_respects M E j h) t
  · intro f
    apply fields_set h
    intro v y vy
    exact congrArg (p f) vy
  · exact fun _ _ _ _ _ _ _ => h
  · exact fun _ => rfl

/-- If the recorded end is not a failure, no failed constant or
internal stop was used on the way to it. -/
def Predict (p : F → U Nat) (z : Z → Nat) (w : Flow F Z) (n : Nat) :=
  ∀ y, w.tip = some y → n = applyWord p w.letters (z y)

def Oracle (j : Slot) (o : Ops M E Nat) :=
  ∀ {F Z : Type} (p : F → U Nat) (z : Z → Nat),
    Respect (Predict p z) (copyOp M E j failed) o

theorem predict_none (p : F → U Nat) (z : Z → Nat) (n : Nat) :
    Predict p z failed n := by
  intro y h
  cases h

theorem copy_oracle (j : Slot) : Oracle j (copy M E j) := by
  intro F Z p z
  constructor
  · exact predict_none _ _ _
  · exact fun _ _ _ _ _ _ _ => predict_none _ _ _
  · intro m u u' v v' k k' hu hv hk
    have h := predict_none p z 3
    apply hk _ (tagged_black h)
    apply fields_set h
    exact fun _ _ _ => hk (fields_set h (hu j)) (tagged_black h)

theorem pair_oracle (j i : Slot) : Oracle j (pair M E j i) := by
  intro F Z p z
  constructor
  · exact predict_none _ _ _
  · exact fun _ _ _ _ _ _ _ => predict_none _ _ _
  · intro m u u' v v' k k' hu hv hk
    have h := predict_none p z 3
    apply hk _ (tagged_black h)
    apply fields_set h
    intro _ _ _
    apply hk _ (tagged_black h)
    intro l
    by_cases e : l = j
    · subst l
      simpa only [set, ite_true, ↓reduceIte] using hu j
    · simp only [set, ite_eq_right e]
      exact fun _ _ _ => predict_none _ _ _

theorem predicted (j : Slot) {o : Ops M E Nat} (ok : Oracle j o)
    {u : Field M E F T} {w : List F} (h : clean j u w)
    (p : F → Frame Nat) (b : T → B Nat) (x : Nat) :
    atField o p b u x = applyWord (fun r => p r j) w x := by
  let z : Option Empty → Nat := push x void
  let R := Predict (fun r => p r j) z
  have e (r : F) : Fields R (place failed j prepend r) (p r) := by
    intro i
    by_cases a : i = j
    · subst i
      simp only [place, set, ↓reduceIte]
      intro v y h i a
      exact congrArg (p r j) (h i a)
    · simp only [place, set, ite_eq_right a]
      exact fun _ _ _ => predict_none _ _ _
  have a : R (record j u) (atField o p b u x) :=
    transfer (ok _ z) u e (fun _ _ _ _ _ _ _ => predict_none _ _ _)
      (fun r s h => by cases h; rfl)
  unfold clean at h
  rw [h] at a
  exact a none rfl

theorem clean_copy (j : Slot) {u : Field M E F T} {w : List F}
    (h : clean j u w) (p : F → U Nat) :
    trial (copy M E j) j p u = applyWord p w := by
  funext x
  simpa only [trial, place, set, ↓reduceIte] using
    predicted j (copy_oracle j) h (place 3 j p) (black 3) x

end Matching.Adversary.Five
