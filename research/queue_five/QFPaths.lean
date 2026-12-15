import QFPair

/-! # Two extreme paths in every reached reference -/

namespace Matching.Adversary.Five

variable {M E F T Z : Type} {side : Bool}

def proj (s : Bool) {A : Type _} (l r : A) := if s then r else l
def tests (s : Bool) (v : B Nat) (x : Nat) := if s then v 3 x else v x 3

def checks (s g : Bool) (v : Tags Nat) (x : Nat) :=
  tests s (v false) (if g then tests s (v true) x else x)

def pathOps (E : Type) (get : M → Bool) (i : Slot) (s : Bool) : Ops M E Nat where
  bad := 3
  stop := fun _ u v => u i (tests s v 0) + 1
  move := fun m u v k =>
    k (set 3 i (fun z => u i (checks s (get m) v z))) (fun _ => proj s)

theorem path_enters (get : M → Bool) (c : Slot) (s : Bool) :
    Enters (pathOps E get c s) := fun _ _ _ _ => ⟨_,_,rfl⟩

inductive Goes (s : Bool) :
    {X Y W : Type} → Node M E X Y W → W → Prop where
  | point {X Y W : Type} {z : W} : Goes (X := X) (Y := Y) s (.point z) z
  | tag {X Y W : Type} {z : W} {b : Y} {l r : Node M E X Y W}
      (h : Goes s (proj s l r) z) : Goes s (.tag b l r) z
  | move {X Y W : Type} {z : W} {m : M} {u : Slot → Node M E X Y (Option W)}
      {v : Bool → Node M E X Y (Bool ⊕ W)} {k : Node M E (Option X) (Bool ⊕ Y) W}
      (h : Goes s k z) : Goes s (.move m u v k) z

def lane (get : M → Bool) (s : Bool) (c : Slot) (p : F → U Nat) (z : Z → Nat)
    (t : Node M E F T Z) :=
  run (pathOps E get c s) (place 3 c p) (fun _ => proj s) z t

def probeRef (get : M → Bool) (s : Bool) (c : Slot) (p : F → U Nat) (t : Ref M E F T) :=
  atRef (pathOps E get c s) (place 3 c p) (fun _ => proj s) t

theorem step_lane (get : M → Bool) (s : Bool) (c : Slot) (p : F → U Nat)
    (z : Z → Nat) (m : M) (u v) (k : Node M E (Option F) (Bool ⊕ T) Z) :
    lane get s c p z (.move m u v k) =
      lane get s c
        (push (fun x => lane get s c p (push
          (checks s (get m) (fun i l r => lane get s c p (two l r z) (v i)) x) z) (u c)) p)
        z k := by
  have e : Sum.elim (fun _ : Bool => proj s (A := Nat))
      (fun _ : T => proj s) = (fun _ => proj s) := by
    funext r
    cases r <;> rfl
  simp only [lane,run,pathOps,push_set,e]

theorem lane_zero (get : M → Bool) (t : Node M E F T Z)
    {p q : F → U Nat} {x y : Z → Nat}
    (h : lane get side .a p x t = 0) (k : lane get side .g q y t = 0) :
    ∃ z, Goes side t z ∧ x z = 0 ∧ y z = 0 := by
  induction t with
  | dead => cases h
  | point z => exact ⟨z,.point,h,k⟩
  | field i f t ih =>
    by_cases e : i = .a
    · subst i
      simp [lane,run,place,set,constU] at k
    · simp [lane,run,place,set,e,constU] at h
  | tag b l r lh rh =>
    cases side with
    | false =>
      obtain ⟨z,d,a,b⟩ := lh h k
      exact ⟨z,.tag d,a,b⟩
    | true =>
      obtain ⟨z,d,a,b⟩ := rh h k
      exact ⟨z,.tag d,a,b⟩
  | stop => cases h
  | move m u v t _ _ ih =>
    rw [step_lane] at h k
    obtain ⟨z,d,a,b⟩ := ih h k
    exact ⟨z,.move d,a,b⟩

theorem tests_zero (get : M → Bool) (t : Ref M E F T)
    {p q : F → U Nat} {x y : Nat}
    (h : tests side (probeRef get side .a p t) x = 0)
    (k : tests side (probeRef get side .g q t) y = 0) :
    Goes side t (.inl side) ∧ x = 0 ∧ y = 0 := by
  cases side with
  | false =>
    obtain ⟨z,goes,left,right⟩ := lane_zero (side := false) get t (p := p) (q := q)
      (x := two x 3 void) (y := two y 3 void) h k
    rcases z with (b|a)
    · cases b
      · exact ⟨goes,left,right⟩
      · cases left
    · cases a
  | true =>
    obtain ⟨z,goes,left,right⟩ := lane_zero (side := true) get t (p := p) (q := q)
      (x := two 3 x void) (y := two 3 y void) h k
    rcases z with (b|a)
    · cases b
      · cases left
      · exact ⟨goes,left,right⟩
    · cases a

def watched (s g : Bool) (v : Bool → Ref M E F T) :=
  Goes s (v false) (.inl s) ∧ (g = true → Goes s (v true) (.inl s))

theorem checks_zero (get : M → Bool) (g : Bool) (v : Bool → Ref M E F T)
    {p q : F → U Nat} {x y : Nat}
    (h : checks side g (fun i => probeRef get side .a p (v i)) x = 0)
    (k : checks side g (fun i => probeRef get side .g q (v i)) y = 0) :
    watched side g v ∧ x = 0 ∧ y = 0 := by
  obtain ⟨d,a,b⟩ := tests_zero get (v false) h k
  cases g with
  | false => exact ⟨⟨d,by simp⟩,a,b⟩
  | true =>
    obtain ⟨f,l,r⟩ := tests_zero get (v true) (p := p) (q := q) (x := x) (y := y)
      (side := side) a b
    exact ⟨⟨d,fun _ => f⟩,l,r⟩

inductive Checked (get : M → Bool) (s : Bool) :
    {X Y : Type} → Body M E X Y → List Bool → Prop where
  | stop {X Y : Type} {e : E} {u : Slot → Field M E X Y} {v : Ref M E X Y}
      (h : Goes s v (.inl s)) : Checked get s (.stop e u v) []
  | skip {X Y : Type} {m : M} {u : Slot → Field M E X Y} {v : Bool → Ref M E X Y}
      {k : Body M E (Option X) (Bool ⊕ Y)} {path : List Bool}
      (tail : Checked get s k path) : Checked get s (.move m u v k) (false :: path)
  | keep {X Y : Type} {m : M} {u : Slot → Field M E X Y} {v : Bool → Ref M E X Y}
      {k : Body M E (Option X) (Bool ⊕ Y)} {path : List Bool}
      (ok : watched s (get m) v) (tail : Checked get s k path) :
      Checked get s (.move m u v k) (true :: path)

def chainTest (get : M → Bool) (s : Bool) (i : Slot) (p : F → U Nat) (m : M)
    (v : Bool → Ref M E F T) (x : Nat) :=
  checks s (get m) (fun j => probeRef get s i p (v j)) x

theorem lane_suffix (get : M → Bool) (s : Bool) {t : Body M E F T} {r : F} {path : List Bool}
    (sp : Spine t) (h : Aligned t r path) (p q : F → U Nat) :
    ∃ x y, lane get s .a p void t = p r x + 1 ∧
      lane get s .g q void t = q r y + 1 ∧
      (x = 0 → y = 0 → Checked get s t path) := by
  induction sp generalizing path with
  | @stop X Y e u v =>
    have d := stop_aligned h
    have f := h .a
    cases f
    have step (c : Slot) (w : X → U Nat) :
        lane get s c w void (.stop e u v) =
        w r (tests s (probeRef get s c w v) 0) + 1 := by
      unfold lane
      rw [run,reads_frame d _ (path_enters _ _ _)]
      simp only [pathOps,place,set,↓reduceIte,probeRef]
      rfl
    exact ⟨_,_,step .a p,step .g q,fun x y => .stop (tests_zero get v x y).1⟩
  | @move X Y k m u v _ ih =>
    cases path with
    | nil => cases h .a
    | cons b path =>
      cases b with
      | false =>
        rw [step_lane,step_lane]
        obtain ⟨x,y,l,g,w⟩ := ih (skip_aligned h)
          (push (fun x => lane get s .a p (push
            (chainTest get s .a p m v x) void) (u .a)) p)
          (push (fun y => lane get s .g q (push
            (chainTest get s .g q m v y) void) (u .g)) q)
        exact ⟨x,y,l,g,fun a b => .skip (w a b)⟩
      | true =>
        obtain ⟨d,rk⟩ := keep_aligned h
        have step (c : Slot) (w : X → U Nat) :
            lane get s c w void (.move m u v k) =
            lane get s c (push (fun x => w r (chainTest get s c w m v x)) w) void k := by
          rw [step_lane]
          congr 2
          funext z
          have g := d c (pathOps E get c s) (path_enters _ _ _) (place 3 c w)
            (fun _ => proj s) (push (chainTest get s c w m v z) void)
          simp only [apply_cons,apply_nil,push,place,set,↓reduceIte] at g
          exact g
        rw [step,step]
        obtain ⟨x,y,l,g,w⟩ := ih rk
          (push (fun x => p r (chainTest get s .a p m v x)) p)
          (push (fun y => q r (chainTest get s .g q m v y)) q)
        refine ⟨chainTest get s .a p m v x,chainTest get s .g q m v y,l,g,?_⟩
        intro x0 y0
        obtain ⟨f,l,r⟩ := checks_zero get (get m) v (side := s)
          (p := p) (q := q) (x := x) (y := y) x0 y0
        exact .keep f (w l r)

theorem path_result (get : M → Bool) (s : Bool) {t : Body M E Unit T} {path : List Bool}
    (sp : Spine t) (h : Aligned t () path)
    (a : lane get s .a (fun _ => id) void t = 1)
    (g : lane get s .g (fun _ => id) void t = 1) :
    Checked get s t path := by
  obtain ⟨x,y,l,r,v⟩ := lane_suffix get s sp h (fun _ => id) (fun _ => id)
  rw [l] at a
  rw [r] at g
  exact v (Nat.succ.inj a) (Nat.succ.inj g)

end Matching.Adversary.Five
