import AdvCounter

/-! # Calling the unknown once

Take any test q : T → a and answer r : a in an arbitrary parameter
context. A new observer g : a → o lets us replace q t = r by

  z (λ y. g (q y)) = g r.

The witness z might call its argument again inside y. Cancel the
outside g first. Then make g ignore its input. All the inner calls
become the same closed function, independently of the parameters.
This works even when o already occurs in T, a or the context. -/

namespace Matching.Adversary.Marker

open Powers (Counts Model dark black nil)
variable {Γ Δ : Ctx} {a b T : Ty} {j : Nat} {D : Nat → Type}

abbrev Ask (j : Nat) (T : Ty) := T ⇒ O j
abbrev Subject (j : Nat) (T : Ty) := Ask j (Ask j T)
abbrev Env (j : Nat) (a : Ty) (Γ : Ctx) := (a ⇒ O j) :: Γ

def plug (t : Tm Δ a) (u : Tm [a] b) : Tm Δ b := sub (push t empty) u

theorem closed (K : Constants D) (e : Assignment D Γ) (t : Tm [] a)
    (d : Assignment D []) : eval K e (sub empty t) = eval K d t := by
  rw [eval_sub]
  congr 1
  funext _ i
  cases i

theorem eval_plug (K : Constants D) (e : Assignment D Γ) (t : Tm Γ a) (u : Tm [a] b)
    (d : Assignment D []) :
    eval K e (plug t u) = eval K (extend (eval K e t) d) u := by
  rw [plug,eval_sub]
  congr 1
  funext _ i
  cases i with
  | vz => rfl
  | vs i => cases i

/-- With just k : T → o in scope the only nonconstant heads are k
and k u. The argument u may itself mention k. -/
inductive Call (j : Nat) (T : Ty) : {a : Ty} → Tm [Ask j T] a → Prop
  | name : Call j T (.var .vz)
  | use (u : Tm [Ask j T] T) : Call j T (.app (.var .vz) u)

theorem classify : {a : Ty} → (v : Tm [Ask j T] a) → Head v →
    (∀ e, eval dark e v = black a) ∨ Call j T v
  | _, .var .vz, _ => .inr .name
  | _, .var (.vs i), _ => nomatch i
  | _, .con _, _ => .inl (fun _ => rfl)
  | _, .app f t, .app h _ => by
      rcases classify f h with p | p
      · exact .inl (fun e => congrFun (p e) (eval dark e t))
      · cases p
        exact .inr (.use t)

theorem head_call (z : Tm [] (Subject j T)) (k : Model (Ask j T))
    (h : eval dark nil z k = some 0) :
    ∃ u : Tm [Ask j T] T, Conv z (.lam (.app (.var .vz) u)) := by
  obtain ⟨w,m,l,_⟩ := normal_exists z
  cases l with
  | @lam _ _ _ v p =>
    cases p with
    | base p =>
      rcases classify v p with dead | hit
      · have eq := (congrFun (m.semantic dark nil) k).trans (dead (extend k nil))
        rw [h] at eq
        cases eq
      · cases hit with
        | use u => exact ⟨u,m⟩


def tag (v : Tm (Env j a Γ) a) : Tm (Env j a Γ) (O j) :=
  .app (.var .vz) v

def probe (j : Nat) (q : Tm Γ (T ⇒ a)) : Tm (Env j a Γ) (Ask j T) :=
  .lam (.app (.var (.vs .vz)) (.app (ren shift (ren shift q)) (.var .vz)))

def test (q : Tm Γ (T ⇒ a)) (z : Tm [] (Subject j T)) : Tm (Env j a Γ) (O j) :=
  .app (sub empty z) (probe j q)

theorem eval_probe (K : Constants D) (e : Assignment D (Env j a Γ))
    (q : Tm Γ (T ⇒ a)) (y : Val D T) :
    eval K e (probe j q) y = e .vz (eval K e (ren shift q) y) := by
  change e .vz (eval K (extend y e) (ren shift (ren shift q)) y) = _
  rw [eval_ren]
  rfl

theorem cancel {v w : Tm (Env j a Γ) a} (h : Conv (tag v) (tag w)) : Conv v w := by
  have p : Code.app a (.var Γ.length) (nf v) = Code.app a (.var Γ.length) (nf w) :=
    h.same_nf
  exact conv_iff.mpr (Code.app.inj p).2.2

theorem expose (q : Tm Γ (T ⇒ a)) (r : Tm Γ a) (z : Tm [] (Subject j T))
    (h : Conv (test q z) (tag (ren shift r))) :
    ∃ u : Tm [Ask j T] T, Conv
      (.app (ren shift q) (plug (probe j q) u)) (ren shift r) := by
  let e : Assignment Counts (Env j a Γ) :=
    extend (D := Counts) (a := a ⇒ O j) (fun _ => some 0) (fun {b} _ => black b)
  have p : eval dark e (sub empty z) (eval dark e (probe j q)) = some 0 :=
    h.semantic dark e
  rw [closed dark e z nil] at p
  obtain ⟨u,m⟩ := head_call z _ p
  refine ⟨u,cancel (Conv.trans (Conv.symm ?_) h)⟩
  apply by_eval
  intro v
  let d : Assignment Tree [] := fun x => nomatch x
  change eval rigid v (sub empty z) (eval rigid v (probe j q)) =
    v .vz (eval rigid v (ren shift q) (eval rigid v (plug (probe j q) u)))
  rw [closed rigid v z d,m.semantic rigid d,eval_plug rigid v _ _ d]
  exact eval_probe rigid v q _

def forget (j : Nat) (T : Ty) : Tm [] (Ask j T) := .lam (.con 0)

theorem extract (q : Tm Γ (T ⇒ a)) (r : Tm Γ a) (z : Tm [] (Subject j T))
    (h : Conv (test q z) (tag (ren shift r))) :
    ∃ t : Tm [] T, Conv (.app q (sub empty t)) r := by
  obtain ⟨u,m⟩ := expose q r z h
  refine ⟨plug (forget j T) u,by_eval ?_⟩
  intro e
  let d : Assignment Tree [] := fun x => nomatch x
  let v : Assignment Tree (Env j a Γ) :=
    extend (a := a ⇒ O j) (fun _ => rigid (O j) 0) e
  have erase : eval rigid v (probe j q) = eval rigid d (forget j T) := by
    funext y
    rw [eval_probe]
    rfl
  have p := m.semantic rigid v
  rw [eval,eval_ren,eval_ren,eval_plug rigid v _ _ d,erase] at p
  rw [eval,closed rigid e _ d,eval_plug rigid d _ _ d]
  exact p


def choose (j : Nat) (t : Tm [] T) : Tm [] (Subject j T) :=
  .lam (.app (.var .vz) (sub empty t))

theorem choose_wins (j : Nat) (q : Tm Γ (T ⇒ a)) (r : Tm Γ a) (t : Tm [] T)
    (h : Conv (.app q (sub empty t)) r) :
    Conv (test q (choose j t)) (tag (ren shift r)) := by
  apply by_eval
  intro e
  let d : Assignment Tree [] := fun x => nomatch x
  let k := eval rigid e (probe j q)
  have w := h.semantic rigid (fun x => e (.vs x))
  rw [eval,closed rigid _ t d] at w
  change eval rigid e (sub empty (choose j t)) k = e .vz (eval rigid e (ren shift r))
  rw [closed rigid e _ d]
  change k (eval rigid (extend k d) (sub empty t)) = _
  rw [closed rigid _ t d]
  unfold k
  rw [eval_probe,eval_ren,eval_ren]
  exact congrArg (e .vz) w

/-- No hypotheses on the type, constants, or the other parameters.
In particular the observed expression need not be a numeral. -/
theorem one_call (j : Nat) (q : Tm Γ (T ⇒ a)) (r : Tm Γ a) :
    (∃ z : Tm [] (Subject j T), Conv (test q z) (tag (ren shift r))) ↔
    ∃ t : Tm [] T, Conv (.app q (sub empty t)) r := by
  constructor
  · rintro ⟨z,h⟩
    exact extract q r z h
  · rintro ⟨t,h⟩
    exact ⟨_,choose_wins j q r t h⟩

end Matching.Adversary.Marker

/- Both numerical tests put the single call under the two binders
of the target. Its argument may mention f and x but cannot mention z. -/
namespace Matching.Adversary.Numeral

open Powers (Counts Model dark nil up numeral observe)
open Trim (o U C)
open Marker (Ask Subject)
variable {Γ : Ctx} {T : Ty} {n : Nat}

def run (p : Tm [T] C) (x : Model T) := eval dark (extend x nil) p

def keep : Ren [] Γ := fun i => nomatch i

def outer (v : Tm [o,U] (Ask 0 T)) : Tm [Subject 0 T] C :=
  .lam (.lam (.app (.var (.vs (.vs .vz))) (ren (rlift (rlift shift)) v)))

def base : Assignment Counts [o,U] :=
  extend (D := Counts) (a := o) (some 0) (extend (D := Counts) (a := U) up nil)

theorem eval_outer (v : Tm [o,U] (Ask 0 T)) (σ : Sub [Subject 0 T] []) :
    Conv (sub σ (outer v)) (numeral n) ↔ eval dark nil (σ .vz) (eval dark base v) = some n := by
  rw [← Powers.recognize,observe,eval_sub]
  let e := @extend [U,Subject 0 T] o Counts (some 0)
    (extend (D := Counts) (a := U) up (fun i => eval dark nil (σ i)))
  have k : eval dark e (ren (rlift (rlift shift)) v) = eval dark base v := by
    rw [eval_ren]
    have he : (fun {b} (j : Var [o,U] b) => e (rlift (rlift shift) j)) = @base := by
      funext _ j
      cases j with
      | vz => rfl
      | vs j => cases j with
        | vz => rfl
        | vs i => cases i
    rw [he]
  change eval dark nil (σ .vz) (eval dark e (ren (rlift (rlift shift)) v)) = _ ↔ _
  rw [k]

end Matching.Adversary.Numeral
