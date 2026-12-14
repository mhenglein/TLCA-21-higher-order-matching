import StretchSpreadFit

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open TraceCut (Fits)
open Ground (higher expense)
open Callback (PartialFit)

def Plug (t : Tm Γ a) :=
  ∀ {Δ} (ρ : Ren Γ Δ) {n : Nat}, count Δ + 1 ≤ n → PartialFit n (ren ρ t)

def Plugs (σ : Sub Γ Δ) := ∀ {a} (x : Var Γ a), Plug (σ x)

variable {Γ Δ Θ : Ctx} {a b : Ty} {n i r m : Nat} {σ : Sub Γ Δ} {u : Tm Δ a}

theorem Plug.renamed (h : Plug u) (ρ : Ren Δ Θ) : Plug (ren ρ u) := by
  intro Ξ τ n q
  rw [ren_ren]
  exact h _ q

theorem Plug.direct (x : Var Γ a) : Plug (.var x) := by
  intro Δ ρ n q
  have b : count Δ ≤ n := Nat.le_trans (Nat.le_succ _) q
  exact PartialFit.head b (.var _) (Cellular.within _ b)

theorem Plugs.more (p : Plugs σ) : Plugs (slift (b := a) σ) := by
  intro b x
  cases x with
  | vz => exact Plug.direct _
  | vs j => exact Plug.renamed (p j) shift

theorem partial_feed {f : Tm Γ (Iter a b m)}
    (p : ∀ v : Vec m (Tm Γ a), (∀ j, Fits n (v j)) → PartialFit n (feed f v)) :
    PartialFit n f := by
  induction m with
  | zero => exact p Fin.elim0 (fun j => Fin.elim0 j)
  | succ m ih =>
    intro t h
    apply ih
    intro w v
    apply p (Fin.cases t w)
    intro j
    cases j using Fin.cases with
    | zero => exact h
    | succ j => exact v j

theorem inline_width (t : Tm Γ a) (σ : Sub Γ Δ) (p : Plugs σ)
    (l : (higher Δ).length + 1 + expense t ≤ n) :
    (Long t → ∃ u, Conv (sub σ t) u ∧ Fits n u) ∧
    (Head t → PartialFit n (sub σ t)) := by
  have d : (higher Δ).length + 1 ≤ n := by omega
  induction t generalizing Δ with
  | var x =>
    have g : PartialFit n (σ x) := by
      have z := p x (fun i => i) d
      rwa [ren_id] at z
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

end Matching.StretchOps
