import AdvQueueEval

/-! The write interpretation branches into both possible supplies.
A read uses the three successor computations as its three arguments. -/
namespace Matching.Adversary.Queue

open Trim
open Powers (closed_sub join)
open Colours (Hue P singleM call)

variable {α : Type} {N : Nat} {Γ : Ctx} (r : Representation α N) (g : Game α)

def resume (k : Tm Γ (Result (State N))) (s : α) (x : Tm Γ C) :=
  Tm.app (.app k (sub empty (atState (r.pack s)))) x

def send (k : Tm Γ (P ⇒ Result (State N))) (e : Hue × α) (x : Tm Γ C) :=
  resume r (.app k (sub empty (Colours.code (singleM e.1)))) e.2 x

def finish : Tm [] (Result (State N)) :=
  .lam (.lam (table r (.var (.vs .vz)) (fun s => sub empty (scale (!g.ok s)))))

def receive : Tm [] (ReadOp (State N)) :=
  .lam (.lam (.lam (.lam (table r (.var (.vs .vz)) (fun s =>
    call (.var (.vs (.vs (.vs .vz)))) (fun i =>
      resume r (.var (.vs (.vs .vz))) (g.get s i) (.var .vz)))))))

def branch (b : Bool) : Tm [] (WriteOp (State N)) :=
  .lam (.lam (.lam (table r (.var (.vs .vz)) (fun s => join
    (send r (.var (.vs (.vs .vz))) (g.put s b false) (.var .vz))
    (send r (.var (.vs (.vs .vz))) (g.put s b true) (.var .vz))))))

def actions : Ops (State N) := ⟨finish r g,receive r g,branch r g⟩

def move (k : Tm [] (Result (State N))) (s : α) (x : Tm [] C) :=
  Tm.app (.app k (atState (r.pack s))) x

def play (k : Tm [] (P ⇒ Result (State N))) (e : Hue × α) (x : Tm [] C) :=
  move r (.app k (Colours.code (singleM e.1))) e.2 x

theorem resume_sub (k : Tm Γ (Result (State N))) (s : α) (x : Tm Γ C) (σ : Sub Γ []) :
    sub σ (resume r k s x) = move r (sub σ k) s (sub σ x) := by
  rw [resume,sub,sub,closed_sub]
  rfl

theorem send_sub (k : Tm Γ (P ⇒ Result (State N))) (e : Hue × α) (x : Tm Γ C)
    (σ : Sub Γ []) : sub σ (send r k e x) = play r (sub σ k) e (sub σ x) := by
  rw [send,resume_sub,sub,closed_sub]
  rfl

theorem finish_eq (s : α) (x : Tm [] C) :
    Conv (move r (finish r g) s x) (scale (!g.ok s)) := by
  apply (Conv.app (Conv.beta _ _) (.refl x)).trans
  apply (Branch.lam_row _ _ _).trans
  apply (table_at _ s _ _ _ rfl).trans
  rw [closed_sub]
  exact .refl _

theorem receive_eq (t : Tm [] P) (k : Tm [] (Result (State N))) (s : α) (x : Tm [] C) :
    Conv (move r (.app (.app (receive r g) t) k) s x)
      (call t (fun i => move r k (g.get s i) x)) := by
  apply (Conv.app (Conv.app (Conv.app (Conv.beta _ _) (.refl k)) (.refl _)) (.refl x)).trans
  apply (Conv.app (Conv.app (Branch.lam_row _ _ _) (.refl _)) (.refl _)).trans
  apply (Conv.app (Branch.lam_row _ _ _) (.refl _)).trans
  apply (Branch.lam_row _ _ _).trans
  apply (table_at _ s _ _ _ rfl).trans
  rw [call,sub,sub,sub,resume_sub,resume_sub,resume_sub]
  exact .refl _

theorem branch_eq (b : Bool) (k : Tm [] (P ⇒ Result (State N))) (s : α) (x : Tm [] C) :
    Conv (move r (.app (branch r g b) k) s x)
      (join (play r k (g.put s b false) x) (play r k (g.put s b true) x)) := by
  apply (Conv.app (Conv.app (Conv.beta _ _) (.refl _)) (.refl x)).trans
  apply (Conv.app (Branch.lam_row _ _ _) (.refl _)).trans
  apply (Branch.lam_row _ _ _).trans
  apply (table_at _ s _ _ _ rfl).trans
  rw [join,sub,sub,send_sub,send_sub]
  exact .refl _

end Matching.Adversary.Queue
