import AdvProduct

/-! # Indistinguishable inputs, parity and sequential tests -/

/-! All Boolean tables at one structured target, using a fixed pair of
pure order-four inputs invisible to terminal tests. -/
namespace Matching.Adversary.Hidden

open Trim
open Cellular (Tracks)

abbrev B := C ⇒ C ⇒ C
variable {Γ Δ : Ctx} {a : Ty} {n : Nat}

/-- Choose which multiplier to leave alone. Both sides have the same
terminal behavior, since a trimmed multiplier tracks its original. -/
def bit (d : Bool) : Tm Γ B :=
  .lam (.lam (.lam (.app (.app (control d) (.var (.vs (.vs .vz))))
    (.app (.app (control (!d)) (.var (.vs .vz))) (.var .vz)))))

theorem order : B.order = 4 := rfl

theorem bit_tracks (d e : Bool) : Tracks (Γ := Γ) (bit d) (bit e) := by
  intro i c v w h p q s r t u f g k
  unfold bit
  rw [Cellular.lam_value,Cellular.lam_value,Cellular.lam_value,
    Cellular.lam_value,Cellular.lam_value,Cellular.lam_value]
  let v' : Cellular.Env (U :: C :: C :: Γ) := Cellular.add f (Cellular.add r (Cellular.add p v))
  let w' : Cellular.Env (U :: C :: C :: Γ) := Cellular.add g (Cellular.add t (Cellular.add q w))
  have hw : Cellular.Related i v' w' :=
    Cellular.raise (Cellular.raise (Cellular.raise h s) u) k
  have l := control_tracks (!d) (!e) i c v' w' hw r t u f g k
  let arg (a : Bool) : Tm (U :: C :: C :: Γ) U :=
    .app (.app (control (!a)) (.var (.vs .vz))) (.var .vz)
  exact control_tracks d e i c v' w' hw p q s
    (Cellular.give c (arg d) v') (Cellular.give c (arg e) w') l

theorem pick (d e f : Bool) :
    Conv (Γ := Γ) (.app (.app (bit d) (scale e)) (scale f))
      (scale (if d then e else f)) := by
  cases d <;> cases e <;> cases f <;> exact conv_iff.mpr rfl

def inputs : Nat → Ctx → Ctx
  | 0, Γ => Γ
  | n+1, Γ => B :: inputs n Γ

def supply : {n : Nat} → (Fin n → Bool) → Sub Γ Δ → Sub (inputs n Γ) Δ
  | 0, _, σ => σ
  | n+1, v, σ => push (bit (v 0)) (supply (n := n) (fun j => v j.succ) σ)

theorem opaque_inputs (u v : Fin n → Bool) (σ : Sub Γ Δ) :
    Cellular.Better (supply u σ) (supply v σ) := by
  induction n with
  | zero => exact fun x i c e f p => Cellular.same c i (σ x) e f p
  | succ n ih =>
    intro _ x
    cases x with
    | vz => exact bit_tracks _ _
    | vs x => exact ih (fun j => u j.succ) (fun j => v j.succ) x

/-- One successful leaf test cannot identify any bit, however the
inputs are used and whatever the types of the fixed parameters. -/
theorem leaves (u v : Fin n → Bool) (σ : Sub Γ Δ) (t : Tm (inputs n Γ) a)
    (l : Cellular.terminal (nf (sub (supply u σ) t)) = true) :
    Conv (sub (supply u σ) t) (sub (supply v σ) t) :=
  conv_iff.mpr (Cellular.observed _ _ (Cellular.better_term (opaque_inputs u v σ) _) l)

def prepend (b : Bool) (v : Fin n → Bool) : Fin (n+1) → Bool :=
  fun j => Fin.cases (motive := fun _ => Bool) b v j

def compile : {n : Nat} → ((Fin n → Bool) → Bool) → Tm (inputs n []) C
  | 0, P => scale (!(P Fin.elim0))
  | n+1, P => .app (.app (.var .vz)
      (ren shift (compile (n := n) (fun v => P (prepend true v)))))
      (ren shift (compile (n := n) (fun v => P (prepend false v))))

theorem under_bit (u : Fin (n+1) → Bool) (t : Tm (inputs n []) a) :
    sub (supply u (empty (Δ := []))) (ren shift t) =
      sub (supply (fun j : Fin n => u j.succ) (empty (Δ := []))) t := by
  exact sub_ren t shift (supply u empty)

theorem computes (P : (Fin n → Bool) → Bool) (u : Fin n → Bool) :
    Conv (Γ := []) (sub (supply u empty) (compile P)) (scale (!(P u))) := by
  induction n with
  | zero =>
    have e : u = Fin.elim0 := by funext j; exact Fin.elim0 j
    subst u
    rw [compile]
    cases (P Fin.elim0) <;> exact .refl _
  | succ n ih =>
    let v : Fin n → Bool := fun j => u j.succ
    have hp := ih (fun z => P (prepend true z)) v
    have hn := ih (fun z => P (prepend false z)) v
    rw [compile,sub,sub,under_bit,under_bit]
    refine (Conv.app (Conv.app (.refl _) hp) hn).trans ?_
    refine (pick (u 0) (!(P (prepend true v))) (!(P (prepend false v)))).trans ?_
    have e : prepend (u 0) v = u := by
      funext j
      cases j using Fin.cases <;> rfl
    cases r : u 0 <;> rw [r] at e <;> simp only [Bool.false_eq_true,ite_false,ite_true,e] <;>
      exact .refl _

/-- The equivalent observation with both the head and its argument bound.
The target and the entire test use no constants. -/
theorem pure (P : (Fin n → Bool) → Bool) (u : Fin n → Bool) :
    Conv (sub (supply u empty) (compile P)) (one (Γ := [])) ↔ P u = true := by
  have h := computes P u
  constructor
  · intro p
    have r := (h.symm.trans p).same_nf
    cases e : P u with
    | false => rw [e] at r; cases r
    | true => rfl
  · intro p
    refine h.trans ?_
    rw [p]
    exact .refl _

def test (P : (Fin n → Bool) → Bool) : Tm (inputs n []) o :=
  .app (.app (compile P) (.con 1)) (.con 2)

/-- One fixed target F a realizes every relation on a finite Boolean cube. -/
theorem realizes (P : (Fin n → Bool) → Bool) (u : Fin n → Bool) :
    Conv (sub (supply u empty) (test P)) target ↔ P u = true := by
  have h := Conv.app (Conv.app (computes P u) (Conv.refl (.con 1))) (Conv.refl (.con 2))
  constructor
  · intro p
    have r := (h.symm.trans p).same_nf
    cases e : P u with
    | false => rw [e] at r; cases r
    | true => rfl
  · intro p
    refine h.trans ?_
    rw [p]
    exact conv_iff.mpr rfl

end Matching.Adversary.Hidden

/-! The usual three tests for parallel conjunction. Work in the
partial Boolean model with strict conditionals and divergence. -/
namespace Matching.Adversary.Sequential

open Trim (o)

abbrev P (_ : Nat) := Option Bool
abbrev V := Val P

def compatible (x y z : Option Bool) : Prop :=
  x = none ∨ y = none ∨ x = y ∧ y = z

def related : (a : Ty) → V a → V a → V a → Prop
  | .atom _, x, y, z => compatible x y z
  | .arr a b, f, g, h => ∀ x y z, related a x y z → related b (f x) (g y) (h z)

def bottom : (a : Ty) → V a
  | .atom _ => none
  | .arr _ b => fun _ => bottom b

def branch (a : Ty) (p : Option Bool) (x y : V a) : V a :=
  match p with
  | none => bottom a
  | some true => x
  | some false => y

theorem first (a : Ty) (y z : V a) : related a (bottom a) y z := by
  induction a with
  | atom => exact Or.inl rfl
  | arr _ _ _ ih => exact fun _ _ _ _ => ih _ _

theorem second (a : Ty) (x z : V a) : related a x (bottom a) z := by
  induction a with
  | atom => exact Or.inr (Or.inl rfl)
  | arr _ _ _ ih => exact fun _ _ _ _ => ih _ _

theorem strict_if (a : Ty) :
    related (o ⇒ a ⇒ a ⇒ a) (branch a) (branch a) (branch a) := by
  intro p q r t x y z v x' y' z' w
  change compatible p q r at t
  rcases t with e|e|⟨e,d⟩
  · subst p; exact first _ _ _
  · subst q; exact second _ _ _
  · subst p; subst q
    cases r with
    | none => exact first _ _ _
    | some b => cases b <;> assumption

theorem bool (b : Bool) : related o (some b) (some b) (some b) :=
  Or.inr (Or.inr ⟨rfl,rfl⟩)

variable {Γ : Ctx} {a : Ty}

theorem fundamental (c : Constants P) (pr : ∀ a i, related a (c a i) (c a i) (c a i))
    (t : Tm Γ a) (e f g : Assignment P Γ)
    (env : ∀ {b} (x : Var Γ b), related b (e x) (f x) (g x)) :
    related a (eval c e t) (eval c f t) (eval c g t) := by
  induction t with
  | var x => exact env x
  | con i => exact pr _ _
  | app _ _ ih h => exact ih e f g env _ _ _ (h e f g env)
  | lam _ ih =>
    intro x y z r
    apply ih (extend x e) (extend y f) (extend z g)
    intro _ j
    cases j with
    | vz => exact r
    | vs j => exact env j

abbrev gate := o ⇒ o ⇒ o

def demands (t : V gate) : Prop :=
  t (some false) none = some false ∧
  t none (some false) = some false ∧
  t (some true) (some true) = some true

theorem impossible {t : V gate} (h : related gate t t t) : ¬ demands t := by
  rintro ⟨l,r,q⟩
  have p : compatible (t (some false) none) (t none (some false))
      (t (some true) (some true)) :=
    h _ _ _ (Or.inr (Or.inl rfl)) _ _ _ (Or.inl rfl)
  simp [compatible,l,r,q] at p

/-- Applies to every choice of primitive constants preserving the
relation, including both Booleans, bottom and strict if at each type. -/
theorem no_program (c : Constants P) (pr : ∀ a i, related a (c a i) (c a i) (c a i))
    (t : Tm [] gate) :
    ¬ demands (eval (Γ := []) c (fun x => nomatch x) t) :=
  impossible (fundamental c pr t _ _ _ (fun x => nomatch x))

end Matching.Adversary.Sequential

/-! Repetition of the whole continuation fails to enforce sequential
choice. This counterprogram passes the three equations at the full
function type, for every pair of positive repeat counts. -/
namespace Matching.Adversary.Parallel

open Trim
open Hidden (B bit)

variable {Γ : Ctx} {a : Ty}

def repeatFun : Nat → Tm Γ U → Tm Γ o → Tm Γ o
  | 0, _, x => x
  | n+1, f, x => .app f (repeatFun n f x)

/-- An attempted code for divergence. Use n+2 repetitions to fail
all ordinary tests on positive numerals against one. -/
def stuck (n : Nat) : Tm Γ B :=
  .lam (.lam (.lam (.lam (repeatFun (n+2)
    (.app (.var (.vs (.vs (.vs .vz)))) (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))))
    (.var .vz)))))

/-- Freeze the endpoint x. Replace p by (fun h _ => p h x). -/
def freeze : Tm (o :: U :: C :: Γ) C :=
  .lam (.lam (.app (.app (.var (.vs (.vs (.vs (.vs .vz))))) (.var (.vs .vz)))
    (.var (.vs (.vs .vz)))))

def read (d : Bool) : Tm Γ (B ⇒ A) :=
  .lam (.lam (.lam (.lam (.app (.app (.app (.app (.var (.vs (.vs (.vs .vz))))
    (if d then one else freeze)) (if d then freeze else one)) (.var (.vs .vz))) (.var .vz)))))

abbrev sem (t : Tm [] a) := eval rigid reflectVars t

theorem read_bit (d e : Bool) :
    sem (read d) (sem (bit e)) = sem (control (d != e)) := by
  cases d <;> cases e <;> rfl

theorem eval_read (d : Bool) (e : Assignment Tree Γ) :
    eval rigid e (read d) = sem (read d) := by
  cases d <;> rfl

theorem read_stuck (d : Bool) (n : Nat) :
    sem (read d) (sem (stuck n)) = sem I := by
  funext m f x
  cases d <;> rfl

/-- R b c p q f = (read false b (read false c p)) ((read true b q) f). -/
def answer : Tm [] (B ⇒ B ⇒ B) :=
  .lam (.lam (.lam (.lam (.lam
    (.app (.app (.app (read false) (.var (.vs (.vs (.vs (.vs .vz))))))
      (.app (.app (read false) (.var (.vs (.vs (.vs .vz))))) (.var (.vs (.vs .vz)))))
      (.app (.app (.app (read true) (.var (.vs (.vs (.vs (.vs .vz)))))) (.var (.vs .vz)))
        (.var .vz)))))))

theorem action (b c : Obj B) (p q : Obj C) (f : Obj U) :
    sem answer b c p q f =
    sem (read false) b (sem (read false) c p) (sem (read true) b q f) := by
  change eval rigid reflectVars answer b c p q f = _
  simp only [answer,eval,eval_read,extend]

def responds (x : Tm [] (B ⇒ B ⇒ B)) (b c : Tm [] B) (d : Bool) :=
  Conv (.app (.app x b) c) (bit d)

theorem response {b c : Tm [] B} {d : Bool}
    (h : ∀ p q f, sem answer (sem b) (sem c) p q f = sem (bit d) p q f) :
    responds answer b c d := by
  apply conv_iff.mpr
  unfold nf
  rw [show eval rigid reflectVars (.app (.app answer b) c) =
    eval rigid reflectVars (bit d) from funext fun p => funext fun q => funext (h p q)]

theorem all_counts (m n : Nat) :
    responds answer (bit false) (stuck m) false ∧
    responds answer (stuck n) (bit false) false ∧
    responds answer (bit true) (bit true) true := by
  refine ⟨response ?_,response ?_,response ?_⟩ <;> intro p q f <;>
    simp only [action,read_bit,read_stuck] <;> rfl

end Matching.Adversary.Parallel

/-! A different failure convention goes too far in the other direction.
A dark second argument cannot be ignored selectively under the hidden bit.
The conclusion is exact βη independence at the numeral result type. -/
namespace Matching.Adversary.Silent

open Trim
open Hidden (B bit)
open Cellular (Bits V Le Real zero nil off)

variable {a : Ty} {Γ : Ctx}

def link : (a : Ty) → V a → Obj a → Obj a → Prop
  | .atom _, p, q, r => p = true → q = r
  | .arr a b, p, q, r => ∀ x y z, link a x y z → link b (p x) (q y) (r z)

theorem silent (a : Ty) (x y : Obj a) : link a (zero a) x y := by
  induction a with
  | atom => exact fun h => False.elim (Bool.false_ne_true h)
  | arr _ _ _ ih => exact fun _ _ _ _ => ih _ _

theorem fundamental (t : Tm Γ a) (e : Assignment Bits Γ) (f g : Assignment Tree Γ)
    (p : ∀ {b} (x : Var Γ b), link b (e x) (f x) (g x)) :
    link a (eval off e t) (eval rigid f t) (eval rigid g t) := by
  induction t with
  | var x => exact p x
  | con => exact silent _ _ _
  | app _ _ ih k => exact ih e f g p _ _ _ (k e f g p)
  | lam _ ih =>
    intro x y z r
    apply ih (extend x e) (extend y f) (extend z g)
    intro _ j
    cases j with
    | vz => exact r
    | vs j => exact p j

abbrev read (t : Tm [] a) := Cellular.run t nil
abbrev tree (t : Tm [] a) := eval rigid reflectVars t

theorem closed (t : Tm [] a) : link a (read t) (tree t) (tree t) :=
  fundamental _ _ _ _ (fun x => nomatch x)

theorem inputs (d e : Bool) : Le 0 B (read (bit d)) (read (bit e)) := by
  have p := Hidden.bit_tracks d e 0 (fun _ _ => false) nil nil (fun x => nomatch x)
  have eq : Cellular.paint (fun _ _ => false) = off := by
    funext a j
    cases a <;> rfl
  unfold Cellular.value at p
  rw [eq] at p
  exact p

def invoke (t : Tm [] (B ⇒ a ⇒ C)) (d : Bool) (s : Tm [] a) : Tm [] C :=
  .app (.app t (bit d)) s

theorem survives (t : Tm [] (B ⇒ a ⇒ C)) (d e : Bool) (s : Tm [] a)
    (p : read (invoke t d s) id true = true) :
    read (invoke t e s) id true = true := by
  let elt {b : Ty} (v : Tm [] b) := Cellular.evalD v nil
  let x : Cellular.D o := ⟨true,Real.bit _ _⟩
  let f := elt (.lam (.var .vz) : Tm [] U)
  exact (elt t).property.self 0 (elt (bit d)) (elt (bit e)) (inputs d e)
    (elt s) (elt s) ((elt s).property.self _) f f (f.property.self _)
    x x (x.property.self _) rfl p

/-- The second argument can have arbitrary type, and the two replacements
are arbitrary closed terms. The first argument may change at the same time. -/
theorem independent (t : Tm [] (B ⇒ a ⇒ C)) (d e : Bool) (s y z : Tm [] a)
    (k : read s = zero a) (p : read (invoke t d s) id true = true) :
    Conv (invoke t e y) (invoke t e z) := by
  have h := survives t d e s p
  have m : link a (read s) (tree y) (tree z) := by rw [k]; exact silent _ _ _
  have r := closed t _ _ _ (closed (bit e)) _ _ _ m
  apply conv_iff.mpr
  unfold nf
  have eq : tree (invoke t e y) = tree (invoke t e z) := by
    funext f x
    exact r id f f (fun p q u g b => congrArg f (g b)) true x x (fun _ => rfl) h
  rw [show eval rigid reflectVars (invoke t e y) = eval rigid reflectVars (invoke t e z) from eq]

/-- A stuck constant fully applied to any arguments is dark on bits. -/
def abort : Tm [] B := .lam (.lam (.lam (.lam (.con 0))))

theorem fail_and (t : Tm [] (B ⇒ B ⇒ B)) (s : Tm [] B) (k : read s = zero B) :
    ¬ (Parallel.responds t (bit false) s false ∧
      Parallel.responds t (bit true) (bit false) false ∧
      Parallel.responds t (bit true) (bit true) true) := by
  rintro ⟨p,q,r⟩
  let v : Tm [] (B ⇒ B ⇒ C) := .lam (.lam
    (.app (.app (.app (.app (sub empty t) (.var (.vs .vz))) (.var .vz)) two) one))
  have scale_test (d b : Bool) (u : Tm [] B) (w : Parallel.responds t (bit d) u b) :
      Conv (invoke v d u) (scale b) := by
    have h := Conv.app (Conv.app w (Conv.refl two)) (Conv.refl one)
    have eq : Conv (invoke v d u) (.app (.app (.app (.app t (bit d)) u) two) one) := by
      apply by_eval
      intro e
      have z : ∀ e' : Assignment Tree [B,B], eval rigid e' (sub empty t) = eval rigid e t := by
        intro e'
        rw [eval_sub]
        congr 1
        funext _ i
        cases i
      simp only [invoke,v,eval,z]
      rfl
    apply eq.trans
    apply h.trans
    cases b <;> exact Hidden.pick _ true false
  have h := scale_test false false s p
  have a : read (invoke v false s) id true = true := by
    unfold read Cellular.run
    rw [h.semantic off]
    rfl
  have e := independent v false true s (bit false) (bit true) k a
  have bad := ((scale_test true false _ q).symm.trans (e.trans (scale_test true true _ r))).same_nf
  cases bad

theorem constant_failure (t : Tm [] (B ⇒ B ⇒ B)) :
    ¬ (Parallel.responds t (bit false) abort false ∧
      Parallel.responds t (bit true) (bit false) false ∧
      Parallel.responds t (bit true) (bit true) true) := fail_and t abort rfl

end Matching.Adversary.Silent

/-! Quantitative failures for independent testing on one fixed pair of
signals. Parity needs full arity even as an intersection of necessary
tests. A union of boxes needs exponentially many boxes. -/
namespace Matching.Adversary.Parity

open Hidden Trim

variable {n : Nat}
abbrev Tape (n : Nat) := Fin n → Bool

def sum : {n : Nat} → Tape n → Bool
  | 0, _ => false
  | n+1, u => Bool.xor (u 0) (sum (n := n) (fun j => u j.succ))

def accepts (u : Tape n) : Prop :=
  Conv (sub (supply u empty) (test (fun v => !(sum v)))) target

theorem accepts_iff (u : Tape n) : accepts u ↔ sum u = false := by
  rw [accepts,realizes]
  simp

def set (u : Tape n) (i : Fin n) (b : Bool) : Tape n :=
  fun j => if j = i then b else u j

theorem change (u : Tape n) (i : Fin n) (b : Bool) :
    sum (set u i b) = if b = u i then sum u else !(sum u) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [sum,sum]
      simp only [set,ite_true,Fin.succ_ne_zero,ite_false]
      cases b <;> cases u 0 <;> cases sum (n := n) (fun j => u j.succ) <;> rfl
    | succ i =>
      let w : Tape n := fun j => u j.succ
      have h : (fun j : Fin n => set u i.succ b j.succ) = set w i b := by
        funext j
        simp [set,w]
      rw [sum,h,ih,sum]
      have k : set u i.succ b 0 = u 0 := ite_eq_right (Fin.succ_ne_zero i).symm
      rw [k]
      change (u 0 ^^ (if b = w i then sum w else !(sum w))) =
        if b = w i then (u 0 ^^ sum w) else !(u 0 ^^ sum w)
      split <;> cases u 0 <;> cases sum w <;> rfl

/-- Every necessary test that omits even one coordinate accepts everything. -/
theorem proper (P : Tape n → Prop) (i : Fin n)
    (necessary : ∀ u, accepts u → P u)
    (skips : ∀ u b, P (set u i b) → P u) : ∀ u, P u := by
  intro u
  cases h : sum u with
  | false => exact necessary u ((accepts_iff _).mpr h)
  | true =>
    apply skips u (!(u i))
    apply necessary
    rw [accepts_iff,change,h]
    cases u i <;> rfl

def Box (P : Tape n → Prop) :=
  ∀ u v, P u → P v → ∀ i, P (set u i (v i))

theorem singleton (P : Tape n → Prop) (box : Box P)
    (sound : ∀ u, P u → accepts u) {u v} (p : P u) (q : P v) : u = v := by
  funext i
  have h := (accepts_iff _).mp (sound _ (box u v p q i))
  rw [change,(accepts_iff _).mp (sound _ p)] at h
  split at h
  · next e => exact e.symm
  · cases h

def even (u : Tape n) : Tape (n+1) := prepend (sum u) u

theorem passes (u : Tape n) : accepts (even u) := by
  rw [accepts_iff]
  change (sum u ^^ sum u) = false
  cases sum u <;> rfl

/-- At length n+1 one needs at least one distinct box per n-bit tape. -/
theorem cover {I : Type} (P : I → Tape (n+1) → Prop) (box : ∀ i, Box (P i))
    (exactly : ∀ u, accepts u ↔ ∃ j, P j u) :
    ∃ f : Tape n → I, ∀ u v, f u = f v → u = v := by
  have h (u : Tape n) := (exactly _).mp (passes u)
  let f (u : Tape n) := Classical.choose (h u)
  refine ⟨f,?_⟩
  intro u v m
  have q : P (f u) (even v) := by rw [m]; exact Classical.choose_spec (h v)
  have e := singleton (P (f u)) (box _) (fun t p => (exactly t).mpr ⟨_,p⟩)
    (Classical.choose_spec (h u)) q
  funext j
  exact congrFun e j.succ

theorem odd (k : Nat) : sum (n := 2*k+1) (fun _ => true) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,sum,sum,ih]
    rfl

/-- Redirection may change many positions at once. Keeping all successes
requires every position to be read when the length is odd. -/
theorem no_merge (k : Nat) (f : Fin (2*k+1) → Fin (2*k+1))
    (preserve : ∀ u, accepts u → accepts (u ∘ f)) :
    ∀ j, ∃ i, f i = j := by
  intro j
  apply Classical.byContradiction
  intro h
  let t : Tape (2*k+1) := fun _ => true
  have e : set t j false ∘ f = t := by
    funext i
    exact ite_eq_right (fun y => h ⟨i,y⟩)
  have p : accepts (set t j false) := by
    rw [accepts_iff,change,odd]
    rfl
  have s := preserve _ p
  rw [e,accepts_iff,odd] at s
  cases s

end Matching.Adversary.Parity
