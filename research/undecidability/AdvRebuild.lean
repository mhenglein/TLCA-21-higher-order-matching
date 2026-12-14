import AdvRows

/-! Read the distinguished parameter once at most. The outer copy of
the body checks whether it was needed. This preserves ALL observations
in the cellular bit model, including on non-selector inputs to the
original typed problem. -/
namespace Matching.Adversary

open Cellular (Bits Real V D Le Imp Related Env raw value paint Selects)

variable {Γ Δ : Ctx} {a : Ty} {i n : Nat}

abbrev Body (Γ : Ctx) (i n : Nat) := Tm (K i n :: Γ) (O i)

def put (z : Tm (a :: Γ) a) : Sub (a :: Γ) (a :: Γ) :=
  push z (fun x => .var (.vs x))

def copy (t : Body Γ i n) : Body Γ i n :=
  args (.var .vz) (fun j => sub (put (proj i j)) t)

def rebuild (t : Body Γ i n) : Body Γ i n :=
  sub (put (ignore n (copy t))) t

theorem routed {W : Type} {R : (W → Bool) → Prop} {f : W → V (K i n)}
    (h : Cellular.Route R (K i n) f) (v : Fin n → W → Bool) (p : ∀ j, R (v j)) :
    R (fun w => run (D := Bits) (i := i) (n := n) (f w) (fun j => v j w)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ih (f := fun w => f w (v 0 w)) (h (v 0) (p 0)) (fun j => v j.succ) (fun j => p j.succ)

theorem choose {f : V (K i n)} (p : Real (K i n) f) :
    Selects (I := Fin n) (run (D := Bits) (i := i) (n := n) f) :=
  routed (f := fun _ => f) (p.routed Cellular.constants)
    (fun j w => w j) Cellular.coordinates

theorem upper {f g : V (K i n)} (h : ∀ x, run (D := Bits) (i := i) (n := n) g x = true) :
    Le i (K i n) f g := by
  induction n with
  | zero => exact fun _ _ => h Fin.elim0
  | succ n ih =>
    intro u v _
    exact ih fun x => h (fun j => Fin.cases (motive := fun _ => Bool) v.val x j)

theorem lower {f g : V (K i n)} (h : ∀ x, run (D := Bits) (i := i) (n := n) f x = false) :
    Le i (K i n) f g := by
  induction n with
  | zero => exact fun _ p => False.elim (Bool.false_ne_true ((h Fin.elim0).symm.trans p))
  | succ n ih =>
    intro u v _
    exact ih fun x => h (fun j => Fin.cases (motive := fun _ => Bool) u.val x j)

theorem put_value (c : Cellular.Color) (e : Env (K i n :: Γ))
    (t : Body Γ i n) (z : Tm (K i n :: Γ) (K i n)) :
    value c (sub (put z) t) e =
      value c t (Cellular.add (Cellular.give c z e) (Cellular.tail e)) := by
  rw [value,value,eval_sub]
  congr 1
  funext _ x
  cases x <;> rfl

theorem same_bits (c : Cellular.Color) (e : Env (K i n :: Γ)) (t : Body Γ i n) :
    value c (rebuild t) e = value c t e := by
  let z := ignore n (copy t)
  let d := Cellular.give c z e
  have constZ (x : Fin n → Bool) :
      run (D := Bits) (i := i) (n := n) d.val x = value c (copy t) e :=
    read_ignore _ _ _
  have move : value c (rebuild t) e =
      value c t (Cellular.add d (Cellular.tail e)) := put_value _ _ _ _
  rw [move]
  rcases choose (e .vz).property with ⟨b,h⟩ | ⟨j,h⟩
  · have eq : d = e .vz := by
      apply Subtype.ext
      apply run_ext (i := i) (n := n)
      intro x
      rw [constZ,h]
      unfold copy value
      rw [eval_args]
      exact h _
    rw [eq,Cellular.split]
  · have sel : Cellular.give c (proj i j) e = e .vz := by
      apply Subtype.ext
      apply run_ext (i := i) (n := n)
      intro x
      rw [h]
      exact read_proj _ _ _
    have pick : value c (copy t) e = value c t e := by
      unfold copy value
      rw [eval_args]
      refine (h _).trans ?_
      change value c (sub (put (proj i j)) t) e = _
      rw [put_value,sel,Cellular.split]
      rfl
    have top : Related i (Cellular.tail e) (Cellular.tail e) :=
      fun j => (e (.vs j)).property.self _
    cases b : value c t e with
    | true =>
      have y : Le i (K i n) (e .vz).val d.val :=
        upper (fun x => (constZ x).trans (pick.trans b))
      have p := Cellular.same c i t _ _ (Cellular.raise (x := e .vz) (y := d) top y)
      rw [Cellular.split] at p
      exact p rfl b
    | false =>
      have y : Le i (K i n) d.val (e .vz).val :=
        lower (fun x => (constZ x).trans (pick.trans b))
      have p := Cellular.same c i t _ _ (Cellular.raise (x := d) (y := e .vz) top y)
      rw [Cellular.split] at p
      exact Bool.eq_false_iff.mpr (fun m => Bool.false_ne_true (b.symm.trans (p rfl m)))

theorem preserves (t : Body Γ i n) : Cellular.Tracks t (rebuild t) := by
  intro j c e f h
  rw [same_bits]
  exact Cellular.same c j t e f h

theorem leaf_pass (t : Body Γ i n) (q : Row (K i n :: Γ) i)
    (l : Cellular.terminal (nf q.goal) = true) (h : q.pass t) : q.pass (rebuild t) := by
  have r : Cellular.Tracks (sub q.give t) (sub q.give (rebuild t)) := by
    intro j c e f p
    rw [value,value,eval_sub,eval_sub]
    exact preserves t j c (fun x => Cellular.give c (q.give x) e)
      (fun x => Cellular.give c (q.give x) f) (fun x => Cellular.same c j _ e f p)
  have a := Conv.same_nf h
  exact conv_iff.mpr ((Cellular.observed _ _ r (by rwa [a])).symm.trans a)

end Matching.Adversary
