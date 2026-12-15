import RepeatHeadBuilt

/-! Keep one application of h. All the other uses of h in its
argument may be switched to identities independently. The constant
first slot of a second call recovers h without evaluating the body. -/
namespace Matching.RepeatHead

open Profile (Mask Callback)
open Star (U)

abbrev Ports := Nat → Spine → Spine
abbrev Box (Γ : Ctx) := Mask → Inputs Γ → Ports → Spine

def Free (i : Nat) (f : Box Γ) :=
  ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (v : Mask → Inputs Δ → Ports),
    (∀ j, Built (Γ := Δ) (a := U i) (fun m e => v m e j)) →
    Built (Γ := Δ) (a := .atom i) (fun m e => f m (pull ρ e) (v m e))

def arm (v : Ports) (j : Nat) (b : Spine → Spine) : Ports :=
  fun k => if k = j then b else v k

def install (m : Mask) (h : Spine → Spine) (L : List Nat) : Ports :=
  fun j => if j ∈ L ∧ m j then h else id

theorem install_cons (m : Mask) (h : Spine → Spine) (j : Nat) (L : List Nat) :
    install m h (j :: L) = arm (install m h L) j (if m j then h else id) := by
  funext k
  by_cases u : k = j <;> simp [install,arm,u]

variable {Γ : Ctx} {i : Nat} {f : Box Γ} {h : Exp Γ (U i)}

abbrev More (i : Nat) (Γ : Ctx) := U i :: U i :: Γ
abbrev prev (i : Nat) : Ren Γ (More i Γ) := fun x => .vs (.vs x)

def next (i j : Nat) (f : Box Γ) : Box (More i Γ) :=
  fun m e v => e (.vs .vz) (f m (pull (prev i) e) (arm v j (e .vz)))

theorem Free.next (p : Free i f) (j : Nat) : Free i (RepeatHead.next i j f) := by
  intro Δ ρ v g
  let y : Mask → Inputs Δ → Ports := fun m e => arm (v m e) j (e (ρ .vz))
  have b : ∀ k, Built (Γ := Δ) (a := U i) (fun m e => y m e k) := by
    intro k
    by_cases l : k = j
    · have e : (fun m e => y m e k) = (fun _ (e : Inputs Δ) => e (ρ .vz)) :=
        funext fun m => funext fun _ => ite_eq_left l
      rw [e]
      exact .var _
    · have e : (fun m e => y m e k) = (fun m e => v m e k) :=
        funext fun m => funext fun _ => ite_eq_right l
      rw [e]
      exact g k
  exact (Built.var (ρ (.vs .vz))).app (p (fun x => ρ (prev i x)) y b)

theorem Built.same_as {a : Ty} {u v : Exp Γ a} (b : Built u)
    (e : ∀ m env, v m env = u m env) : Built v :=
  (show v = u from funext fun m => funext (e m)).symm ▸ b

theorem guard (a : Built h) (p : Free i f) (L : List Nat) :
    Built (Γ := Γ) (a := .atom i) (fun m e => h m e (f m e (install m (h m e) L))) := by
  induction L generalizing Γ with
  | nil =>
    have g := a.app (p (fun x => x) (fun _ _ _ => id) (fun _ => .same _ _))
    refine g.same_as ?_
    intro m e
    have u : install m (h m e) [] = fun _ => id := by
      funext j
      exact ite_eq_right (by simp)
    rw [u]
    rfl
  | cons j L ih =>
    let W : Exp Γ (Callback i 2) := fun m e c b =>
      h m e (c (f m e (arm (install m (h m e) L) j b)))
    have w : Built W := by
      apply Built.close (a := U i) (b := U i ⇒ .atom i)
      apply Built.close (a := U i) (b := .atom i)
      exact ih (a.ren (prev i)) (p.next j)
    have q := Built.call j w
    refine q.same_as ?_
    intro m e
    exact congrArg (fun v => h m e (f m e v)) (install_cons m (h m e) j L)

end Matching.RepeatHead
