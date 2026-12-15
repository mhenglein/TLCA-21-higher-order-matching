import QFOrder

/-! # The actual nested calls of the word rows -/

namespace Matching.Adversary.Five

structure Layout (M E C : Type) where
  get : M → Bool
  initial : C
  source : M → C
  dest : M → C
  data : M → C
  stop : E → C

variable {M E C F T : Type}

def events (d : Layout M E C) : Plan M E → List (Event C)
  | .stop e w => [.take (d.stop e) w]
  | .move m l r t =>
    .take (d.source m) l ::
    (if d.get m then
      .take (d.data m) r :: .give (d.dest m) :: events d t
    else .give (d.dest m) :: .give (d.data m) :: events d t)

def ledger (d : Layout M E C) (t : Plan M E) := Event.give d.initial :: events d t

theorem scoped_events (d : Layout M E C) {n : Nat} {p : Plan M E}
    (h : Scoped d.get n p) : ScopedEvents n (events d p) := by
  induction p generalizing n with
  | stop e w => exact ⟨h.2,trivial⟩
  | move m l r t ih =>
    rw [Scoped] at h
    rw [events,ScopedEvents]
    refine ⟨h.1.2,?_⟩
    cases e : d.get m with
    | false =>
      simpa only [Bool.false_eq_true,↓reduceIte,ScopedEvents] using
        ih (n := n+2) (by simpa [e,width] using h.2.2)
    | true =>
      have hr : Earlier n r := by simpa [e] using h.2.1
      exact ⟨hr.2,ih (n := n+1) (by simpa [e,width] using h.2.2)⟩

theorem scoped_ledger (d : Layout M E C) {p : Plan M E} (h : Scoped d.get 1 p) :
    ScopedEvents 0 (ledger d p) := scoped_events d h

def frame (g d s : U Nat) : Frame Nat
  | .a => id
  | .g => g
  | .d => d
  | .s => s

def atFrame (f : Frame Nat) (b : Computation Nat) :=
  f .a (b (f .g) (f .d) (f .s))

def useTag (test : Test C) (c : C) (v : B Nat) (x : Nat) :=
  if test.pick c then v x x else x

def useMove (d : Layout M E C) (test : Test C) (m : M) (v : Tags Nat) (x : Nat) :=
  useTag test (d.source m) (v false)
    (if d.get m then useTag test (d.data m) (v true) x else x)

def spawn (d : Layout M E C) (test : Test C) (m : M)
    (k : Frame Nat → Tags Nat → Nat) : Computation Nat :=
  bindMark test (d.dest m) (fun p =>
    if d.get m then fun g t s => k (frame g t s) (newTags true p id)
    else bindMark test (d.data m) (fun q g t s => k (frame g t s) (newTags false p q)))

def wordOps (d : Layout M E C) (test : Test C) (x : Nat) : Ops M E Nat where
  bad := 3
  stop := fun e u v => u .a (useTag test (d.stop e) v (u .d (u .s x)))
  move := fun m u v k =>
    k (set 3 .a (constU (u .a (useMove d test m v
      (spawn d test m k (u .g) (u .d) (u .s)))))) (black 3)

theorem word_shield (d : Layout M E C) (test : Test C) (x : Nat) :
    Shield (wordOps d test x) := fun _ _ _ _ => ⟨_,rfl⟩

def wordRow (d : Layout M E C) (test : Test C) (t : Body M E Unit Unit) (s : U Nat) (x : Nat) :=
  bindMark test d.initial (fun p g h y =>
    run (wordOps d test x) (fun _ => frame g h y) (fun _ => mark p) void t) id id s

def extendLetters (n : Nat) (p : Nat → U Nat) (g : Bool) (h q : U Nat) :=
  if g then putAt n p h else putAt (n+1) (putAt n p h) q

theorem extend_paint {ρ : T → Option Nat} {n : Nat} (h : Bounded ρ n)
    (p : Nat → U Nat) (g : Bool) (s t : U Nat) :
    paint (grow ρ n g) (extendLetters n p g s t) =
      Sum.elim (newTags g s t) (paint ρ p) := by
  funext a
  rcases a with (b|y)
  · cases b <;> cases g <;> simp [paint,grow,newTags,extendLetters,putAt]
  · cases e : ρ y with
    | none => simp [paint,grow,e]
    | some i =>
      have lt := h y i e
      have lt' : i ≠ n+1 := by omega
      cases g <;> simp [paint,grow,e,extendLetters,putAt,Nat.ne_of_lt lt,lt']

theorem off_tags (g : Bool) : newTags g (constU 3) (constU 3) = black 3 := by
  funext b
  cases b <;> cases g <;> rfl

theorem head_paint (p : Nat → U Nat) (h : U Nat) :
    paint initial (putAt 0 p h) = (fun _ => mark h) := by
  funext u
  simp [paint,initial,putAt]

theorem paint_agree {ρ : T → Option Nat} {n : Nat} (h : Bounded ρ n)
    {p q : Nat → U Nat} (a : ∀ i, i < n → p i = q i) :
    paint ρ p = paint ρ q := by
  funext y
  cases e : ρ y with
  | none => simp [paint,e]
  | some i => simp [paint,e,a i (h y i e)]

theorem old_letters (g : Bool) (n : Nat) (p : Nat → U Nat) (s t : U Nat) :
    ∀ i, i < n → extendLetters n p g s t i = p i := by
  intro i h
  have a : i ≠ n+1 := by omega
  cases g <;> simp [extendLetters,putAt,Nat.ne_of_lt h,a]

theorem bind_congr (test : Test C) (c : C) {u v : U Nat → Computation Nat}
    (h : ∀ p g d s, u p g d s = v p g d s) :
    bindMark test c u = bindMark test c v :=
  congrArg _ (funext fun p => funext fun g => funext fun d => funext fun s => h p g d s)

theorem move_score (d : Layout M E C) (test : Test C) (x n : Nat) (m : M)
    (l r : List Nat) (t : Plan M E) (p : Nat → U Nat)
    (v : Tags Nat) (k : Frame Nat → Tags Nat → Nat)
    (a : ∀ z, v false z z = applyWord p l z)
    (b : d.get m = true → ∀ z, v true z z = applyWord p r z)
    (ih : ∀ h s q, k q (newTags (d.get m) h s) =
      atFrame q (play test x (n + width (d.get m))
        (extendLetters n p (d.get m) h s) (events d t))) :
    (fun g t s => useMove d test m v (spawn d test m k g t s)) =
      play test x n p (events d (.move m l r t)) := by
  cases e : d.get m with
  | false =>
    rw [e] at ih
    have step : spawn d test m k =
        play test x n p (.give (d.dest m) :: .give (d.data m) :: events d t) := by
      simp only [spawn,e,Bool.false_eq_true,↓reduceIte,play]
      apply bind_congr
      intro h g l y
      apply congrFun (congrFun (congrFun (bind_congr _ _ _) g) l) y
      intro q a b c
      exact ih h q (frame a b c)
    funext g y s
    simp only [useMove,e,Bool.false_eq_true,↓reduceIte,useTag,step,a,events,play]
  | true =>
    rw [e] at ih
    have step : spawn d test m k =
        play test x n p (.give (d.dest m) :: events d t) := by
      simp only [spawn,e,↓reduceIte,play]
      apply bind_congr
      intro h g l y
      exact ih h id (frame g l y)
    funext g y s
    simp only [useMove,e,↓reduceIte,useTag,step,a,b e,events,play]

theorem plan_score (d : Layout M E C) (test : Test C) (x : Nat)
    {t : Body M E F T} {r : F} {ρ : T → Option Nat} {n : Nat} {plan : Plan M E}
    (h : Presents d.get t r ρ n plan) (a : Bounded ρ n)
    (f : F → Frame Nat) (p : Nat → U Nat) :
    run (wordOps d test x) f (paint ρ p) void t =
      atFrame (f r) (play test x n p (events d plan)) := by
  induction h generalizing p with
  | @stop X Y e u v r ρ n w fields ref =>
    rw [run,reads_frame fields _ (shield_enters (word_shield d test x))]
    have val := read_word ref (word_shield d test x) f p
    unfold atRef at val
    simp only [wordOps,useTag] at val
    simp only [wordOps,useTag,val,events,play,atFrame]
  | @skip X Y m u v k r ρ n plan tail ih =>
    rw [run]
    have eq := ih (erase_bound a)
    simp only [paint_erase] at eq
    exact eq _ p
  | @keep X Y m u v k r ρ n plan l s fields refs tail ih =>
    let o := wordOps d test x
    let body (q : Frame Nat) (b : Tags Nat) :=
      run o (push q f) (Sum.elim b (paint ρ p)) void k
    have onEq (h e q) : body q (newTags (d.get m) h e) =
        atFrame q (play test x (n+width (d.get m))
          (extendLetters n p (d.get m) h e) (events d plan)) := by
      have z := ih (grow_bound a _) (push q f) (extendLetters n p (d.get m) h e)
      rw [extend_paint a] at z
      exact z
    have off (z : Nat) : body (set 3 .a (constU z)) (black 3) = z := by
      rw [← off_tags (d.get m),onEq]
      rfl
    let vv := fun j => atRef o f (paint ρ p) (v j)
    have left (z : Nat) : vv false z z = applyWord p l z :=
      read_word refs.1 (word_shield d test x) f p z z
    have right (g : d.get m = true) (z : Nat) : vv true z z = applyWord p s z := by
      have a := refs.2
      rw [ite_eq_left g] at a
      exact read_word a (word_shield d test x) f p z z
    rw [run,reads_frame fields _ (shield_enters (word_shield d test x))]
    change body (set 3 .a (constU (atFrame (f r)
      (fun g t s => useMove d test m vv (spawn d test m body g t s))))) (black 3) = _
    rw [off,move_score d test x n m l s plan p vv body left right onEq]

theorem row_score (d : Layout M E C) (test : Test C) {t : Body M E Unit Unit}
    {plan : Plan M E} (h : Presents d.get t () initial 1 plan) (s : U Nat) (x : Nat) :
    wordRow d test t s x = times s (points test 0 (ledger d plan)) x := by
  have b : Bounded initial 1 := fun _ _ e => by cases e; decide
  rw [← play_score test x 0 _ (scoped_ledger d (presents_scoped h b))]
  simp only [wordRow,ledger,play]
  apply congrFun (congrFun (congrFun (bind_congr _ _ _) id) id) s
  intro v g t' y
  have z := plan_score d test x h b (fun _ => frame g t' y) (putAt 0 (fun _ => id) v)
  rw [head_paint] at z
  exact z

theorem row_one (d : Layout M E C) (test : Test C) {t : Body M E Unit Unit}
    {plan : Plan M E} (h : Presents d.get t () initial 1 plan) :
    wordRow d test t Nat.succ 0 = 1 ↔
      Correct test.ordered (names test 0 (ledger d plan)) (calls test (ledger d plan)) := by
  rw [row_score _ _ h,times_succ,Nat.zero_add]
  exact points_one _ _ _ (scoped_ledger d
    (presents_scoped h (fun _ _ e => by cases e; decide)))

end Matching.Adversary.Five
