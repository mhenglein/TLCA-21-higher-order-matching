import AdvTrim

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
    cases r : u 0 <;> rw [r] at e <;> simp only [Bool.false_eq_true,if_false,if_true,e] <;>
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
