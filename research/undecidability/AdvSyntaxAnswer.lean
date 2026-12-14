import AdvSyntaxRecipe

/-! Encode both ways to return a protected answer. The child inputs
will be bound by a finite nest of calls. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

def keepTm (t : Tm Γ C) (v : Tm Γ A) : Tm Γ A :=
  .lam (passTm (ren shift t) (.app (ren shift v) (.var .vz)))

def bodyTm (s t : StateTm d Γ) (u : RepliesTm d Γ) (p : Recipe (Fin d)) : Tm Γ A :=
  .lam (use (syntaxOps (ren shift s) (ren shift t) (fun i => ren shift (u i))) (.var .vz) p)

def doneTm (B : Board (Fin d)) (w : Mode (Fin d)) (s : StateTm d Γ) : Tm Γ A :=
  guardTm (d := 1) (keepTm (sampleTm s)
    (bodyTm s s (fun _ => .lam (.var .vz)) (finish B w)))

def joinTm (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act)
    (s t : StateTm d Γ) (u : RepliesTm d Γ) : Tm Γ A :=
  guardTm (d := 1) (keepTm (sampleTm s) (keepTm (sampleTm t)
    (keepTm (.app (u (B.ghost,B.ghost)) (numeral 1)) (bodyTm s t u (visit B P a w)))))

theorem eval_keep (e : Assignment Counts Γ) (t : Tm Γ C) (v : Tm Γ A) :
    eval dark e (keepTm t v) = watch (eval dark e t) (eval dark e v) := by
  funext x
  change eval dark (extend (a := C) x e)
    (passTm (ren shift t) (.app (ren shift v) (.var .vz))) = _
  rw [eval_pass,weaken]
  exact congrArg (pass (eval dark e t)) (congrFun (weaken e (a := C) x v) x)

theorem eval_body (e : Assignment Counts Γ) (s t : StateTm d Γ)
    (u : RepliesTm d Γ) (p : Recipe (Fin d)) :
    eval dark e (bodyTm s t u p) = fun x => use
      (arithmetic (eval dark e s) (eval dark e t) (fun i => eval dark e (u i))) x p := by
  funext x
  apply (eval_recipe (extend (a := C) x e) (ren shift s) (ren shift t)
    (fun i => ren shift (u i)) (.var .vz) p).trans
  simp only [weaken]
  rfl

theorem eval_done (e : Assignment Counts Γ) (B : Board (Fin d))
    (w : Mode (Fin d)) (g : Fin d) (s : StateTm d Γ) :
    eval dark e (doneTm B w s) = done B w g (eval dark e s) := by
  erw [doneTm,eval_guard (d := 1),eval_keep,eval_sample,eval_body]
  rfl

theorem eval_join (e : Assignment Counts Γ) (B : Board (Fin d)) (P : Palette (Fin d))
    (w : Mode (Fin d)) (g : Fin d) (a : Act) (s t : StateTm d Γ) (u : RepliesTm d Γ) :
    eval dark e (joinTm B P w a s t u) =
    join B P w g a (eval dark e s) (eval dark e t) (fun i => eval dark e (u i)) := by
  erw [joinTm,eval_guard (d := 1),eval_keep,eval_sample,eval_keep,eval_sample,eval_keep,eval_body]
  have h : eval dark e (.app (u (B.ghost,B.ghost)) (numeral 1)) =
      eval dark e (u (B.ghost,B.ghost)) (count 1) :=
    congrArg (eval dark e (u (B.ghost,B.ghost))) (eval_n e 1)
  rw [h]
  rfl

theorem done_closed (B : Board (Fin d)) (w : Mode (Fin d)) (g) {s : State d}
    (p : closed (Box d) s) : closed A (done B w g s) := by
  obtain ⟨t,rfl⟩ := p
  exact ⟨doneTm _ _ t,eval_done _ _ _ g _⟩

theorem join_closed (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (g) (a)
    {s t : State d} {u : Replies d} (p : closed (Box d) s) (q : closed (Box d) t)
    (h : ∀ i, closed A (u i)) : closed A (join B P w g a s t u) := by
  obtain ⟨x,rfl⟩ := p
  obtain ⟨y,rfl⟩ := q
  let v := fun i => Classical.choose (h i)
  have k : (fun i => eval dark nil (v i)) = u := funext fun i => Classical.choose_spec (h i)
  refine ⟨joinTm B P w a x y v,?_⟩
  rw [eval_join _ _ _ _ g,k]

end Matching.Adversary.Arena.Code
