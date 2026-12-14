import MaskWordRows
import CallObstruction

/-! Definability in the original syntax, including the whole function
spaces at every binder in the two columns. -/
namespace Matching.MaskWord

open CallDemand

abbrev Env (Γ : Ctx) := Assignment M.Base Γ

def Rep (Γ : Ctx) (A : Ty) (v : Env Γ → M.Value A) :=
  ∃ t : Tm Γ A, Uses K t ∧ ∀ e, eval M.interp e t = v e

variable {Γ Δ : Ctx} {A C : Ty} {n : Nat}

def along (ρ : Ren Γ Δ) (e : Env Δ) : Env Γ := fun j => e (ρ j)

theorem Rep.pull {v : Env Γ → M.Value A} (h : Rep Γ A v) (ρ : Ren Γ Δ) :
    Rep Δ A (fun e => v (along ρ e)) := by
  obtain ⟨t,u,p⟩ := h
  exact ⟨ren ρ t,Samples.rename_uses t u ρ,fun e => (eval_ren _ _ _ _).trans (p _)⟩

theorem Rep.lam {v : Env Γ → M.Value (A ⇒ C)}
    (h : Rep (A :: Γ) C (fun e => v (along shift e) (e .vz))) :
    Rep Γ (A ⇒ C) v := by
  obtain ⟨t,u,p⟩ := h
  exact ⟨.lam t,u,fun e => funext (fun x => p (extend x e))⟩

theorem Rep.app {v : Env Γ → M.Value (A ⇒ C)} {x : Env Γ → M.Value A}
    (h : Rep Γ (A ⇒ C) v) (u : Rep Γ A x) : Rep Γ C (fun e => v e (x e)) := by
  obtain ⟨t,p,l⟩ := h
  obtain ⟨s,q,r⟩ := u
  exact ⟨.app t s,⟨p,q⟩,fun e => by rw [eval,l,r]⟩

theorem Rep.name {v : M.Value A} (h : Rep [] A (fun _ => v)) : Named M K A v := by
  obtain ⟨t,u,e⟩ := h
  exact ⟨t,u,(e M.env).symm⟩

theorem top : Rep (A :: Γ) A (fun e => e .vz) := ⟨.var .vz,trivial,fun _ => rfl⟩

theorem rep_a : Rep Γ O (fun _ => a) :=
  ⟨.con 1,.inl (by exact List.mem_cons_of_mem _ List.mem_cons_self),fun _ => rfl⟩

theorem rep_F : Rep Γ D (fun _ => F) := ⟨.con 2,.inl List.mem_cons_self,fun _ => rfl⟩

theorem rep_blank : Rep Γ O (fun _ => blank) :=
  ⟨.con 0,.inr ⟨0,rfl,rfl⟩,fun _ => rfl⟩

theorem rep_id : Rep Γ D (fun _ => id) := ⟨.lam (.var .vz),trivial,fun _ => rfl⟩

theorem rep_feed {v : Env Γ → Word n} {x : Env Γ → Vec n} {z : Env Γ → B}
    (h : Rep Γ (T n) v) (u : ∀ i, Rep Γ D (fun e => x e i)) (p : Rep Γ O z) :
    Rep Γ O (fun e => feed (v e) (x e) (z e)) := by
  induction n with
  | zero => exact Rep.app (A := O) (C := O) h p
  | succ n ih =>
    exact ih (x := fun e i => x e i.succ) (Rep.app (A := D) (C := T n) h (u 0))
      (fun i => u i.succ)

theorem rep_build (v : Env Γ → Vec n → U)
    (all : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (x : Env Δ → Vec n) (z : Env Δ → B),
      (∀ i, Rep Δ D (fun e => x e i)) → Rep Δ O z →
      Rep Δ O (fun e => v (along ρ e) (x e) (z e))) :
    Rep Γ (T n) (fun e => build (v e)) := by
  induction n generalizing Γ with
  | zero =>
    apply Rep.lam
    exact all shift (fun _ => Fin.elim0) _ (fun j => Fin.elim0 j) top
  | succ n ih =>
    apply Rep.lam
    apply ih (Γ := D :: Γ) (fun e x => v (along shift e) (push (e .vz) x))
    intro Δ ρ x z ux uz
    apply all (fun j => ρ (.vs j)) (fun e => push (e (ρ .vz)) (x e)) z _ uz
    intro j
    cases j using Fin.cases with
    | zero => exact ⟨.var (ρ .vz),trivial,fun _ => rfl⟩
    | succ i => exact ux i

end Matching.MaskWord
