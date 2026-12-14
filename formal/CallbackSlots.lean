import CallbackCut

namespace Matching.Callback

open Ground (higher expense)
open TraceCut (Fits)

variable {Γ Δ : Ctx} {a : Ty} {n i m : Nat} {t : Tm Γ a}

theorem gate_equation (y : Var Γ (H i m)) (s : Word m) (u : Tm Γ (G i m))
    (p : ∀ e : Env Γ, renders e y s (value false e u)) (w : Vec m (Tm Γ (O i))) :
    Conv (feed u w) (feed (.var y) (fun j => offer s j (w j))) := by
  apply value_injective (c := false)
  rw [feed_app,feed_app]
  let z : Vector m := fun j => value false (names false) (w j)
  refine (congrFun (p (names false)) z).trans ?_
  apply congrArg (host (i := i) ((names (Γ := Γ) false) y))
  exact funext (fun j => (value_offer _ s j (w j)).symm)

theorem Entry.fits (p : Entry Γ t) (h : (higher Γ).length + 1 ≤ n) :
    PartialFit n t := by
  have q : (higher Γ).length ≤ n := by omega
  cases p with
  | direct x => exact PartialFit.head q (.var _) (Cellular.within _ q)
  | select y s u v =>
    apply PartialFit.gate
    intro w z
    have f := PartialFit.head q (Head.var y) (Cellular.within _ q)
    exact (f.feed _ (fun j => fits_offer h s j _ (z j))).congr (gate_equation _ _ _ v w)

def Inserts (σ : Sub Γ Δ) := ∀ {a} (x : Var Γ a), Entry Δ (σ x)

theorem Inserts.more {σ : Sub Γ Δ} (p : Inserts σ) : Inserts (slift (b := a) σ) := by
  intro b x
  cases x with
  | vz => exact .direct _
  | vs x => exact (p x).renamed shift

theorem insert_width (t : Tm Γ a) (σ : Sub Γ Δ) (p : Inserts σ)
    (l : (higher Δ).length + 1 + expense t ≤ n) :
    (Long t → ∃ u, Conv (sub σ t) u ∧ Fits n u) ∧
    (Head t → PartialFit n (sub σ t)) := by
  have d : (higher Δ).length + 1 ≤ n := by omega
  induction t generalizing Δ with
  | var x =>
    have g := (p x).fits d
    exact ⟨fun q => by cases q; exact g,fun _ => g⟩
  | @con Γ a i =>
    have g := PartialFit.head (a := a) (n := n) (Γ := Δ)
      (by omega) (Head.con i) rfl
    exact ⟨fun q => by cases q; exact g,fun _ => g⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro v; cases v⟩
    intro v
    cases v with
    | lam w =>
      rw [expense] at l
      have k : (higher (a :: Δ)).length + 1 + expense t ≤ n := by
        rw [Ground.higher_cons]; omega
      obtain ⟨u,v,q⟩ := (ih _ p.more k (by omega)).1 w
      exact ⟨.lam u,.lam v,.lam q.1,(Bool.and_eq_true _ _).mpr
        ⟨Cellular.within _ (by omega),q.2⟩⟩
  | @app Γ a b f t ih iu =>
    rw [expense] at l
    have g : Head (.app f t) → PartialFit n (sub σ (.app f t)) := by
      intro z
      cases z with
      | app u v =>
        have r := (ih σ p (by omega) d).2 u
        obtain ⟨y,x,q⟩ := (iu σ p (by omega) d).1 v
        exact (PartialFit.congr (r _ q) (.app (.refl _) x))
    exact ⟨fun q => by cases q; apply g; assumption,g⟩

end Matching.Callback
