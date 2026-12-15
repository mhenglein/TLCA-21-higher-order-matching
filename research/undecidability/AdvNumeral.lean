import AdvMarker

/-! # One call with a numeral as the whole target

For a test p at Church type, put
  B(p) f x = p (λ_. p f x) (f x).
B maps zero to one and fixes every positive numeral. For n > 1
prefix each call by r ≥ n copies of f. To match r+n we must obtain
n from B(p). Counting steps gives an inner call a cost of at least r.
In the second test all inputs are safe and this increases to r+1.
Together these two facts let us erase even calls under binders. -/

namespace Matching.Adversary.Numeral

open Powers (Counts Model dark black nil up count power numeral observe)
open Trim (o U C)
open Marker (Ask Subject plug)
variable {Γ : Ctx} {a T : Ty} {n : Nat}

abbrev Value := Option Nat
abbrev Test := Value → Value → Prop

def Lift (R : Test) : (a : Ty) → Model a → Model a → Prop
  | .atom _, x, y => R x y
  | .arr a b, f, g => ∀ x y, Lift R a x y → Lift R b (f x) (g y)

theorem rigid_lift {R : Test} (z : R none none) (a : Ty) :
    Lift R a (black a) (black a) := by
  induction a with
  | atom => exact z
  | arr _ _ _ h => exact fun _ _ _ => h

theorem lift_term {R : Test} (z : R none none) (t : Tm Γ a) (e v : Assignment Counts Γ)
    (p : ∀ {b} (j : Var Γ b), Lift R b (e j) (v j)) :
    Lift R a (eval dark e t) (eval dark v t) := by
  induction t with
  | var i => exact p i
  | con => exact rigid_lift z _
  | app _ _ f x => exact f e v p _ _ (x e v p)
  | lam _ h =>
    intro x y k
    apply h (extend x e) (extend y v)
    intro _ i
    cases i with
    | vz => exact k
    | vs i => exact p i

def Apart (x y : Value) := x = some 0 → y = some 1
def Safe (a : Ty) (x : Model a) := Lift Apart a x x
def guard (p : Model C) : Value := p (fun _ => p up (some 0)) (some 1)

theorem up_pos (x) : up x ≠ some 0 := by cases x <;> simp [up]

/-- Compare the two calls when the first returns zero. Otherwise
compare the second call with itself. -/
theorem guard_pos {p : Model C} (h : Safe C p) : guard p ≠ some 0 := by
  by_cases e : p up (some 0) = some 0
  · have v : guard p = some 1 := h up (fun _ => p up (some 0)) (fun x _ _ k => (up_pos x k).elim)
      (some 0) (some 1) (fun _ => rfl) e
    rw [v]
    decide
  · have k : Apart (guard p) (guard p) :=
      h (fun _ => p up (some 0)) (fun _ => p up (some 0)) (fun _ _ _ h => (e h).elim)
        (some 1) (some 1) (fun e => nomatch e)
    exact fun a => nomatch (k a).symm.trans a

theorem guard_true (d : 0 < n) : guard (count n) = some n := by
  have e : count n up (some 0) = some n := by
    clear d
    induction n with
    | zero => rfl
    | succ i ih =>
      change up (count i up (some 0)) = _
      rw [ih]
      rfl
  unfold guard
  erw [e]
  cases n with
  | zero => cases d
  | succ => rfl


/-- Three evaluations. The first counts steps. The second asks whether
a step was taken, by returning w at every step. The third counts again
with all inner calls erased. Only the second evaluation needs safe inputs. -/
def Tracks (n : Nat) (w : Value) : (a : Ty) → Model a → Model a → Model a → Prop
  | .atom _, x, y, z =>
      (∀ i, i < n → x = some i → z = some i) ∧
      (y = some n → w = some n ∧ (x = some n → z = some n))
  | .arr a b, f, g, h => ∀ x y z, Safe a y → Tracks n w a x y z →
      Tracks n w b (f x) (g y) (h z)

variable {w : Value}

theorem rigid_tracks (a : Ty) : Tracks n w a (black a) (black a) (black a) := by
  induction a with
  | atom => exact ⟨fun _ _ e => e, fun e => nomatch e⟩
  | arr _ _ _ h => exact fun _ _ _ _ _ => h

theorem tracks_term (t : Tm Γ a) (e v r : Assignment Counts Γ)
    (s : ∀ {b} (j : Var Γ b), Safe b (v j))
    (p : ∀ {b} (j : Var Γ b), Tracks n w b (e j) (v j) (r j)) :
    Tracks n w a (eval dark e t) (eval dark v t) (eval dark r t) := by
  induction t with
  | var i => exact p i
  | con => exact rigid_tracks _
  | app _ y f x =>
    exact f e v r s p _ _ _ (lift_term (R := Apart) (by intro k; cases k) y v v s) (x e v r s p)
  | lam _ h =>
    intro x y z l k
    apply h (extend x e) (extend y v) (extend z r)
    · intro _ i
      cases i with
      | vz => exact l
      | vs i => exact s i
    · intro _ i
      cases i with
      | vz => exact k
      | vs i => exact p i

theorem step (n : Nat) (w : Value) : Tracks n w U up (fun _ => w) up := by
  intro x y z _ h
  have hi (i : Nat) (d : i ≤ n) (e : up x = some i) : up z = some i := by
    cases x with
    | none => cases e
    | some j =>
      change some (j+1) = some i at e
      have p := Option.some.inj e
      rw [h.1 j (by omega) rfl]
      exact e
  exact ⟨fun i d => hi i (Nat.le_of_lt d),fun k => ⟨k,hi n (Nat.le_refl n)⟩⟩

theorem recover {p q : Model C} (d : 1 < n) (h : Safe C p)
    (k : ∀ t, Tracks n t C p p q) (a : guard p = some n) :
    q up (some 0) = some n := by
  let t := p up (some 0)
  have l : t ≠ some 0 := by
    intro r
    have i : guard p = some 1 :=
      h up (fun _ => t) (fun x _ _ e => (up_pos x e).elim) (some 0) (some 1) (fun _ => rfl) r
    exact Nat.ne_of_lt d (Option.some.inj (i.symm.trans a))
  have pos : Safe U (fun _ => t) := fun _ _ _ e => (l e).elim
  have base : Tracks n t o (some 0) (some 1) (some 0) :=
    ⟨fun _ _ e => e,fun e => (Nat.ne_of_lt d (Option.some.inj e)).elim⟩
  have z := k t _ _ _ pos (step n t) (some 0) (some 1) (some 0) (fun e => nomatch e) base
  exact (z.2 a).2 (z.2 a).1


variable {r : Nat}

def run (p : Tm [T] C) (x : Model T) := eval dark (extend x nil) p

def send (r : Nat) (p : Tm [T] C) : Model (Ask 0 T) :=
  fun x => power (X := Value) up r (guard (run p x))

theorem offset (r : Nat) (x : Value) : power up r x = Powers.offset r x := by
  induction r with
  | zero => exact (Powers.offset_zero x).symm
  | succ i ih =>
    rw [power,ih]
    cases x <;> simp [up,Powers.offset,Nat.succ_add]

theorem run_safe {x : Model T} (p : Tm [T] a) (h : Safe T x) : Safe a (eval dark (extend x nil) p) := by
  apply lift_term (R := Apart) (by intro e; cases e) p (extend x nil) (extend x nil)
  intro _ j
  cases j with
  | vz => exact h
  | vs i => cases i

theorem run_tracks {x y : Model T} {p : Tm [T] a} (s : Safe T x) (k : Tracks n w T x x y) :
    Tracks n w a (eval dark (extend x nil) p) (eval dark (extend x nil) p)
      (eval dark (extend y nil) p) := by
  apply tracks_term
  · intro _ j
    cases j with
    | vz => exact s
    | vs i => cases i
  · intro _ j
    cases j with
    | vz => exact k
    | vs i => cases i

theorem send_safe (p : Tm [T] C) (d : 0 < r) : Safe (Ask 0 T) (send r p) := by
  intro x y _ e
  cases r with
  | zero => cases d
  | succ => exact (up_pos _ e).elim

theorem send_tracks (p : Tm [T] C) (d : n ≤ r) :
    Tracks n w (Ask 0 T) (send r p) (send r p) (black (Ask 0 T)) := by
  intro x y _ h _
  have t (v : Model T) (m : Nat) (e : send r p v = some m) :
      ∃ i, guard (run p v) = some i ∧ r+i = m := by
    rw [send,offset] at e
    cases k : guard (run p v) with
    | none => rw [k] at e; cases e
    | some i => rw [k] at e; exact ⟨i,rfl,Option.some.inj e⟩
  constructor
  · intro m l e
    obtain ⟨i,_,a⟩ := t x m e
    omega
  · intro e
    obtain ⟨i,b,a⟩ := t y n e
    have j : i = 0 := by omega
    subst i
    exact (guard_pos (run_safe p h) b).elim

/-- A successful outer call can replace every use of its own
callback inside the argument by an uninterpreted constant function. -/
theorem erase (p : Tm [T] C) (u : Tm [Ask 0 T] T) (d : 1 < n) (l : n ≤ r)
    (h : send r p (eval dark (extend (send r p) nil) u) = some (r+n)) :
    observe (plug (plug (Marker.forget 0 T) u) p) = some n := by
  let x := eval dark (extend (send r p) nil) u
  let y := eval dark (extend (black (Ask 0 T)) nil) u
  have s := send_safe p (show 0 < r by omega)
  have a : Safe T x := run_safe u s
  have g : guard (run p x) = some n := by
    change send r p x = some (r+n) at h
    rw [send,offset] at h
    cases e : guard (run p x) with
    | none => rw [e] at h; cases h
    | some i =>
      rw [e] at h
      exact congrArg some (Nat.add_left_cancel (Option.some.inj h))
  rw [observe,Marker.eval_plug dark nil _ _ nil,Marker.eval_plug dark nil _ _ nil]
  exact recover (p := run p x) (q := run p y) d (run_safe p a)
    (fun _ => run_tracks (p := p) a (run_tracks (p := u) s (send_tracks p l))) g


/- The typed equation. The body p occurs once. The bound variable
in protect pairs its two evaluations. -/

def protect : Tm Γ (C ⇒ C) :=
  .lam (.lam (.lam
    (.app (.app (.var (.vs (.vs .vz)))
      (.lam (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))))
        (.var (.vs .vz)))))
      (.app (.var (.vs .vz)) (.var .vz)))))

def keep : Ren [] Γ := fun i => nomatch i

def argument (r : Nat) (p : Tm [T] C) : Tm [o,U] (Ask 0 T) :=
  .lam (Powers.word (.var (.vs (.vs .vz)))
    (.app (.app (.app protect (ren (rlift keep) p)) (.var (.vs (.vs .vz))))
      (.var (.vs .vz))) r)

def outer (v : Tm [o,U] (Ask 0 T)) : Tm [Subject 0 T] C :=
  .lam (.lam (.app (.var (.vs (.vs .vz))) (ren (rlift (rlift shift)) v)))

def instanceAt (r n : Nat) (p : Tm [T] C) : Problem :=
  ⟨[Subject 0 T],C,outer (argument r p),numeral (r+n)⟩

def base : Assignment Counts [o,U] :=
  extend (D := Counts) (a := o) (some 0) (extend (D := Counts) (a := U) up nil)

theorem eval_arg (r : Nat) (p : Tm [T] C) : eval dark base (argument r p) = send r p := by
  funext y
  let e := @extend [o,U] T Counts y base
  have h : (fun {b} (j : Var [T] b) => e (rlift keep j)) = @extend [] T Counts y nil := by
    funext _ j
    cases j with
    | vz => rfl
    | vs j => cases j
  refine (Powers.eval_word dark e (.var (.vs (.vs .vz))) _ r).trans ?_
  have k : eval dark e (ren (rlift keep) p) = run p y := by
    rw [eval_ren,h]
    rfl
  change power (X := Value) up r (guard (eval dark e (ren (rlift keep) p))) = _
  rw [k]
  rfl

theorem solves_iff (p : Tm [T] C) (σ : Sub [Subject 0 T] []) :
    Solves (instanceAt r n p) σ ↔ eval dark nil (σ .vz) (send r p) = some (r+n) := by
  change Conv (sub σ (outer (argument r p))) (numeral (r+n)) ↔ _
  rw [← Powers.recognize,observe,eval_sub]
  let e := @extend [U,Subject 0 T] o Counts (some 0)
    (extend (D := Counts) (a := U) up (fun i => eval dark nil (σ i)))
  have k : eval dark e (ren (rlift (rlift shift)) (argument r p)) = send r p := by
    rw [eval_ren]
    have he : (fun {b} (j : Var [o,U] b) => e (rlift (rlift shift) j)) = @base := by
      funext _ j
      cases j with
      | vz => rfl
      | vs j => cases j with
        | vz => rfl
        | vs i => cases i
    rw [he,eval_arg]
  change eval dark nil (σ .vz) (eval dark e (ren (rlift (rlift shift)) (argument r p))) = _ ↔ _
  rw [k]


theorem extract (p : Tm [T] C) (d : 1 < n) (l : n ≤ r)
    (σ : Sub [Subject 0 T] []) (h : Solves (instanceAt r n p) σ) :
    ∃ t : Tm [] T, Conv (plug t p) (numeral n) := by
  have a := (solves_iff p σ).mp h
  let R : Test := fun x y => x ≠ none → y = some 0
  have b : eval dark nil (σ .vz) (fun _ => some 0) = some 0 :=
    lift_term (R := R) (by intro e; exact (e rfl).elim) (σ .vz) nil nil (fun i => nomatch i)
      (send r p) (fun _ => some 0) (fun _ _ _ _ => rfl) (by rw [a]; simp)
  obtain ⟨u,m⟩ := Marker.head_call (σ .vz) _ b
  rw [m.semantic dark] at a
  exact ⟨_,Powers.recognize.mp (erase p u d l a)⟩

theorem choose (p : Tm [T] C) (r : Nat) (d : 0 < n) {t : Tm [] T}
    (h : Conv (plug t p) (numeral n)) :
    Solves (instanceAt r n p) (push (Marker.choose 0 t) empty) := by
  have e : run p (eval dark nil t) = count n := by
    have a := h.semantic dark nil
    rw [Marker.eval_plug dark nil t p nil] at a
    apply a.trans
    exact funext fun _ => funext (Powers.eval_numeral dark nil n _)
  apply (solves_iff _ _).mpr
  change send r p (eval dark (extend (send r p) nil) (sub empty t)) = some (r+n)
  erw [Marker.closed dark _ t nil,send,e,guard_true d,offset]
  rfl

/-- A single head call, one ground atom in the wrapper, and the
Church numeral r+n as the complete right side. -/
theorem one_number (p : Tm [T] C) (d : 1 < n) (l : n ≤ r) :
    Solvable (instanceAt r n p) ↔ Solvable ⟨[T],C,p,numeral n⟩ := by
  constructor
  · rintro ⟨σ,h⟩
    obtain ⟨t,k⟩ := extract p d l σ h
    exact ⟨push t empty,k⟩
  · rintro ⟨σ,h⟩
    have e : @push [] [] T (σ .vz) empty = @σ := by
      funext _ j
      cases j with
      | vz => rfl
      | vs i => cases i
    have k : Conv (plug (σ .vz) p) (numeral n) := by rw [plug,e]; exact h
    exact ⟨_,choose p r (by omega) k⟩


/- Sharpness for this wrapper. For 0 < r < n let s = n-r.
The source can only get the input s back or fail. A nested call
in a constant function gives s+r = n and wins the modified test. -/

def short (s : Nat) : Tm [U] C :=
  .lam (.lam (.app (.var (.vs (.vs .vz)))
    (Powers.word (.var (.vs .vz)) (.var .vz) s)))

def twice : Tm [] (Subject 0 U) :=
  .lam (.app (.var .vz) (.lam (.app (.var (.vs .vz)) (.lam (.var .vz)))))

theorem run_short (s : Nat) (v : Model U) (f : Value → Value) (x : Value) :
    run (short s) v f x = v (power f s x) :=
  congrArg v (Powers.eval_word dark
    (extend (a := o) (D := Counts) x (extend (a := U) (D := Counts) f (extend v nil)))
    (.var (.vs .vz)) (.var .vz) s)

theorem short_loses (s : Nat) (d : s ≠ n) :
    ¬ Solvable ⟨[U],C,short s,numeral n⟩ := by
  rintro ⟨σ,h⟩
  have a : observe (sub σ (short s)) = some n := Powers.recognize.mpr h
  rw [observe,eval_sub] at a
  have e : (fun {b} (j : Var [U] b) => eval dark nil (σ j)) =
      @extend [] U Counts (eval dark nil (σ .vz)) nil := by
    funext _ j
    cases j with
    | vz => rfl
    | vs i => cases i
  rw [e] at a
  change run (short s) (eval dark nil (σ .vz)) up (some 0) = some n at a
  erw [run_short,offset] at a
  let R : Test := fun x _ => x ≠ some n
  have k := lift_term (R := R) (by intro v; cases v) (σ .vz) nil nil (fun i => nomatch i)
  exact k (some s) none (fun w => d (Option.some.inj w)) a

theorem short_wins (r s : Nat) (d : 0 < s) :
    Solvable (instanceAt r (r+s) (short s)) := by
  refine ⟨push twice empty,(solves_iff _ _).mpr ?_⟩
  have e : send r (short s) id = some (r+s) := by
    have h : run (short s) id = count s :=
      funext fun f => funext fun x => run_short s id f x
    erw [send,h,guard_true d,offset]
    rfl
  change send r (short s) (fun _ => send r (short s) id) = _
  erw [e,send,guard,run_short,offset]
  rfl

theorem shorter_prefix (r n : Nat) (l : 0 < r) (h : r < n) :
    ∃ p : Tm [U] C, Solvable (instanceAt r n p) ∧ ¬ Solvable ⟨[U],C,p,numeral n⟩ := by
  refine ⟨short (n-r),?_,short_loses _ (by omega)⟩
  have e := short_wins r (n-r) (by omega)
  rwa [Nat.add_sub_of_le (Nat.le_of_lt h)] at e


/-- With no prefix the outer step itself can supply the missing one. -/
def lead (s : Nat) : Tm [U] C :=
  .lam (.lam (.app (.var (.vs .vz)) (.app (.var (.vs (.vs .vz)))
    (Powers.word (.var (.vs .vz)) (.var .vz) s))))

theorem run_lead (s : Nat) (v : Model U) (f : Value → Value) (x : Value) :
    run (lead s) v f x = f (run (short s) v f x) := rfl

theorem zero_prefix (s : Nat) :
    Solvable (instanceAt 0 (s+2) (lead s)) ∧ ¬ Solvable ⟨[U],C,lead s,numeral (s+2)⟩ := by
  constructor
  · refine ⟨push twice empty,(solves_iff _ _).mpr ?_⟩
    have e : send 0 (lead s) id = some (s+1) := by
      have h : run (lead s) id = count (s+1) :=
        funext fun f => funext fun x => congrArg f (run_short s id f x)
      erw [send,h,guard_true (Nat.succ_pos s)]
      rfl
    change send 0 (lead s) (fun _ => send 0 (lead s) id) = _
    erw [e,send,guard,run_lead,run_lead,run_short]
    simp [power,up]
    rfl
  · rintro ⟨σ,h⟩
    have e : observe (sub σ (lead s)) = some (s+2) := Powers.recognize.mpr h
    have b : observe (sub σ (lead s)) = up (observe (sub σ (short s))) := rfl
    rw [b] at e
    apply short_loses s (Nat.ne_of_lt (Nat.lt_succ_self _))
    refine ⟨σ,Powers.recognize.mp ?_⟩
    cases k : observe (sub σ (short s)) with
    | none => rw [k] at e; cases e
    | some i => rw [k] at e; exact congrArg some (Nat.succ.inj (Option.some.inj e))

theorem exact_prefix (n r : Nat) (d : 1 < n) :
    (∀ {T} (p : Tm [T] C), Solvable (instanceAt r n p) ↔ Solvable ⟨[T],C,p,numeral n⟩)
      ↔ n ≤ r := by
  refine ⟨?_,fun h _ p => one_number p d h⟩
  intro h
  apply Nat.le_of_not_lt
  intro e
  by_cases p : r = 0
  · subst r
    obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
    exact (zero_prefix i).2 ((h _).mp (zero_prefix i).1)
  · obtain ⟨t,y,z⟩ := shorter_prefix r n (by omega) e
    exact z ((h t).mp y)

end Matching.Adversary.Numeral
