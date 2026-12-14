import AdvRebuild

/-! An exact non-rectangular success set on pure, terminally indistinguishable
arguments. No external name occurs in either varying input. -/
namespace Matching.Adversary.Trim

open Cellular (Tracks)

abbrev o := O 0
abbrev U := K 0 1
abbrev C := U ⇒ U
abbrev A := C ⇒ C

variable {Γ Δ : Ctx} {a : Ty}

def I : Tm Γ A := .lam (.var .vz)

/-- N p f x = p (fun _ => f (p id x)) x. -/
def N : Tm Γ A :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz)))
    (.lam (.app (.var (.vs (.vs .vz))) (.app (.app (.var (.vs (.vs (.vs .vz))))
      (.lam (.var .vz))) (.var (.vs .vz)))))) (.var .vz))))

def one : Tm Γ C := .lam (.lam (.app (.var (.vs .vz)) (.var .vz)))
def two : Tm Γ C :=
  .lam (.lam (.app (.var (.vs .vz)) (.app (.var (.vs .vz)) (.var .vz))))

def control (b : Bool) : Tm Γ A := if b then I else N
def scale (b : Bool) : Tm Γ C := if b then two else one

def body : Body [o,C] 0 1 := .app (.app (.var (.vs (.vs .vz))) (.var .vz)) (.var (.vs .vz))

theorem control_tracks (d e : Bool) :
    Tracks (Γ := Γ) (control d) (control e) := by
  intro i c v w h
  intro p q rel f g cmp x y r
  have k (p : Cellular.D C) (f : Cellular.D U) (x : Cellular.D o) (a : Bool)
      (v : Cellular.Env Γ) :
      Cellular.value c (control a) v p.val f.val x.val = p.val f.val x.val := by
    cases a with
    | true => rfl
    | false =>
      exact same_bits c (Cellular.add f (Cellular.add x (Cellular.add p Cellular.nil))) body
  rw [k p f x d v,k q g y e w]
  exact rel f g cmp x y r

def twice : Body [o] 0 1 := .app (.var .vz) (.app (.var .vz) (.var (.vs .vz)))

theorem scale_tracks (d e : Bool) : Tracks (Γ := Γ) (scale d) (scale e) := by
  intro i c v w h f g cmp x y r
  have k (f : Cellular.D U) (x : Cellular.D o) (a : Bool) (v : Cellular.Env Γ) :
      Cellular.value c (scale a) v f.val x.val = f.val x.val := by
    cases a with
    | false => rfl
    | true => exact (same_bits c (Cellular.add f (Cellular.add x Cellular.nil)) twice).symm
  rw [k f x d v,k g y e w]
  exact cmp x y r

def trial (d e : Bool) : Sub [A,C] Γ := push (control d) (push (scale e) empty)

/-- The surrounding term may use either input any number of times.
All other parameters have the same arbitrary substitution in both runs. -/
theorem leaves (d e f g : Bool) (σ : Sub Γ Δ) (t : Tm (A :: C :: Γ) a)
    (l : Cellular.terminal (nf (sub (push (control d) (push (scale e) σ)) t)) = true) :
    Conv (sub (push (control d) (push (scale e) σ)) t)
      (sub (push (control f) (push (scale g) σ)) t) := by
  apply conv_iff.mpr
  refine Cellular.observed _ _ (Cellular.better_term ?_ _) l
  intro _ x
  cases x with
  | vz => exact control_tracks _ _
  | vs x =>
    cases x with
    | vz => exact scale_tracks _ _
    | vs x => exact fun i c v w h => Cellular.same c i _ v w h

def test : Tm [A,C] o := .app (.app (.app (.var .vz) (.var (.vs .vz))) (.con 1)) (.con 2)
def target : Tm [] o := .app (.con 1) (.con (a := o) 2)

/-- Success is NAND. Exactly the (I, two) corner fails. -/
theorem table (d e : Bool) :
    Conv (sub (trial d e) test) target ↔ (d && e) = false := by
  rw [conv_iff]
  cases d <;> cases e
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨(fun h => by cases h),(fun h => by cases h)⟩

end Matching.Adversary.Trim
