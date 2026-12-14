import RepeatHeadTwinWipe

/-! The choice of edit is syntactic and shared by all trials.
Keep the outer call if the tail still uses p, u, v or k. -/
namespace Matching.RepeatHead

open Examples (A)
open Twin (Slots Under Test deeper)
open Visit (size)
open Saturation (Form)

variable {Γ : Ctx} {w v : Tm (Under Γ) A} {K : Sig} {z : Slots Γ}

theorem Remains.same (r : Remains wipe w) (e : Inputs Γ) (p q u v k : Endo) :
    Same w (deeper e p q u v k) (deeper e id q id id id) := by
  apply r
  intro _ x y h
  cases x with
  | vz => cases h
  | vs x =>
    cases x with
    | vz => cases h
    | vs x =>
      cases x with
      | vz => cases h
      | vs x =>
        cases x with
        | vz => rfl
        | vs x => cases x; cases h; rfl

theorem Remains.live (r : Remains wipe w) (g : Stable w v) (s : Test)
    (e : Inputs Γ) (h : Endo) :
    RepeatHead.live s h (onTail e v) =
      idleTail (onTail e v) (fun z => h (idleTail (onTail e v) (fun _ => z))) := by
  apply congrArg (idleTail (onTail e v))
  funext y
  apply congrArg h
  cases s <;> exact g _ _ (r.same _ _ _ _ _ _)

structure Less (K : Sig) (q : Bool) (t v : Tm Γ a) : Prop where
  form : Form v q
  valid : Uses K v
  smaller : size v < size t
  stable : Stable t v

inductive OptionAt (z : Slots Γ) (w : Tm (Under Γ) A) :
    Bool → Tm Γ A → Prop
  | keep {v : Tm (Under Γ) A} : Conv (sub wipe w) v → OptionAt z w true (site z v)
  | skip {u : Tm Γ A} : Remains wipe w → Conv (sub (drop z) w) u → OptionAt z w false u

theorem propose (z : Slots Γ) (l : Long w) (g : Uses K w) (q : Bool) :
    ∃ b v, Less K q (site z w) v ∧ OptionAt z w b v := by
  obtain ⟨u,e,a,p,_,z'⟩ := (reduce w g wipe (simple_retie _ _)).1 l
  rcases Nat.lt_or_ge (size u) (size w) with h|h
  · exact ⟨_,site z u,⟨Visit.ends (Twin.long_step a),uses_site _ p,
      by rw [site_size,site_size]; omega,(stable_wipe e).site z⟩,.keep e⟩
  · obtain ⟨v,m,n,b,c⟩ := (Visit.simple_term w g (drop z) (simple_retie _ _)).1 l
    exact ⟨_,_,⟨Visit.ends n,b,by rw [site_size]; omega,stable_drop m⟩,.skip (z' h) m⟩

end Matching.RepeatHead
