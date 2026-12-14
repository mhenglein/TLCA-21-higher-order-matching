import AdvSwitchBits

/-! The two ordinary inputs and the calibration input are mutually
invisible to terminal observations. The extra test itself has to be
structured. -/
namespace Matching.Adversary.Switch

open Trim Hidden
open Cellular (Tracks value Real)

variable {Γ : Ctx} {n : Nat} {a : Ty}

theorem route (f : Cellular.D U) :
    (∃ b, ∀ y, f.val y = b) ∨ f.val = id := by
  rcases Adversary.choose f.property with ⟨b,h⟩ | ⟨i,h⟩
  · exact Or.inl ⟨b,fun y => h (fun _ => y)⟩
  · exact Or.inr (funext fun y => h (fun _ => y))

def Shadow (t : Tm Γ A) :=
  ∀ c v (p : Cellular.D C) (f : Cellular.D U) (x : Cellular.D o),
    value c t v p.val f.val x.val = p.val f.val x.val

theorem short_shadow : Shadow (N (Γ := Γ)) :=
  fun c _ p f x => same_bits c (Cellular.add f (Cellular.add x (Cellular.add p Cellular.nil)))
    Trim.body

theorem full_shadow : Shadow (E (Γ := Γ)) := by
  intro c v p f x
  let i : Cellular.D U := Cellular.evalD (.lam (.var .vz)) Cellular.nil
  let h : Cellular.D U := ⟨p.val id,p.property.ap i.property⟩
  change p.val (fun y => f.val (h.val y)) x.val = _
  rcases route h with ⟨b,w⟩|w
  · have e : (fun y => f.val (h.val y)) = (fun _ => f.val (h.val x.val)) := by
      funext y
      erw [w,w]
    rw [e]
    exact short_shadow c v p f x
  · erw [w]; rfl

theorem double_shadow : Shadow (D (Γ := Γ)) := by
  intro c v p f x
  have q : value c E v p.val f.val = p.val f.val :=
    funext fun y => full_shadow c v p f ⟨y,Real.bit _ _⟩
  change value c E v p.val f.val (value c E v p.val f.val x.val) = _
  rw [q]
  exact (same_bits c (Cellular.add
    (⟨p.val f.val,p.property.ap f.property⟩ : Cellular.D U) (Cellular.add x Cellular.nil))
    Trim.twice).symm

theorem track {s t : Tm Γ A} (p : Shadow s) (q : Shadow t) : Tracks s t := by
  intro i c v w h x y r f g k a b m
  rw [p c v x f a,q c w y g b]
  exact r f g k a b m

theorem pair_tracks {s t u v : Tm Γ A} (a : Shadow s) (b : Shadow t)
    (c : Shadow u) (d : Shadow v) : Tracks (make s t) (make u v) :=
  Branch.apply_tracks (Branch.apply_tracks (Branch.same _) (track a c)) (track b d)

theorem shadow (s t : Option Bool) :
    Tracks (Γ := Γ) (s.elim extra flag) (t.elim extra flag) := by
  have all (b : Option Bool) : ∃ x y : Tm Γ A, Shadow x ∧ Shadow y ∧ b.elim extra flag = make x y := by
    cases b with
    | none => exact ⟨_,_,double_shadow,full_shadow,rfl⟩
    | some b =>
      cases b
      · exact ⟨_,_,short_shadow,full_shadow,rfl⟩
      · exact ⟨_,_,full_shadow,short_shadow,rfl⟩
  obtain ⟨_,_,p,q,h⟩ := all s
  obtain ⟨_,_,r,u,g⟩ := all t
  rw [h,g]
  exact pair_tracks p q r u

def coded (s : Fin n → Option Bool) : Sub (inputs n []) [] :=
  vector (fun i => (s i).elim extra flag)

theorem better (s t : Fin n → Option Bool) : Cellular.Better (coded s) (coded t) := by
  induction n with
  | zero => intro _ i; cases i
  | succ n ih =>
    intro _ i
    cases i with
    | vz => exact shadow _ _
    | vs j => exact ih (fun i => s i.succ) (fun i => t i.succ) j

theorem indistinguishable (s t : Fin n → Option Bool) (v : Tm (inputs n []) a)
    (p : Cellular.terminal (nf (sub (coded s) v)) = true) :
    Conv (sub (coded s) v) (sub (coded t) v) :=
  conv_iff.mpr (Cellular.observed _ _ (Cellular.better_term (better s t) v) p)

end Matching.Adversary.Switch
