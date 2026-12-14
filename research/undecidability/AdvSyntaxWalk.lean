import AdvEngine

/-! Implement the finite list of calls under nested answer binders. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {w : Mode (Fin d)} {g : Fin d}

def save (u : RepliesTm d Γ) (i : Both d) : RepliesTm d (A :: Γ) :=
  put (fun j => ren shift (u j)) i (.var .vz)

def walkTm (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act) :
    {Γ : Ctx} → StateTm d Γ → StateTm d Γ → Tm Γ (Child (Box d)) → Tm Γ Obs →
      List (Both d) → RepliesTm d Γ → Tm Γ Ans
  | _, s,t,_,k,[],u => .app k (joinTm B P w a s t u)
  | _, s,t,h,k,i :: l,u => .app (.app (.app h (tokenTm w i.1)) (tokenTm w i.2))
      (.lam (walkTm B P w a (ren shift s) (ren shift t) (ren shift h) (ren shift k) l (save u i)))

def actionTm (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (g : Fin d)
    (a : Act) : Tm Γ (Step (Box d)) :=
  .lam (.lam (.lam (.lam (walkTm B P w a (.var (.vs (.vs (.vs .vz))))
    (.var (.vs (.vs .vz))) (.var (.vs .vz)) (.var .vz) ((g,g) :: P.pairs)
    (fun _ => .lam (.var .vz))))))

def haltTm (B : Board (Fin d)) (w : Mode (Fin d)) : Tm Γ (Halt (Box d)) :=
  .lam (.lam (.app (.var .vz) (doneTm B w (.var (.vs .vz)))))

theorem eval_save (e : Assignment Counts Γ) (u : RepliesTm d Γ) (x : Model A) (i : Both d) :
    (fun j => eval dark (extend x e) (save u i j)) =
      put (fun j => eval dark e (u j)) i x := by
  funext j
  unfold save put
  split
  · rfl
  · exact weaken _ _ _

theorem eval_walk (e : Assignment Counts Γ) (B : Board (Fin d)) (P : Palette (Fin d))
    (w : Mode (Fin d)) (g : Fin d) (a : Act) (s t : StateTm d Γ) (h : Tm Γ (Child (Box d)))
    (k : Tm Γ Obs) (l : List (Both d)) (u : RepliesTm d Γ) :
    eval dark e (walkTm B P w a s t h k l u) =
    walk B P w g a (eval dark e s) (eval dark e t) (eval dark e h) (eval dark e k) l
      (fun i => eval dark e (u i)) := by
  induction l generalizing Γ with
  | nil => exact congrArg (eval dark e k) (eval_join e B P w g a s t u)
  | cons i l ih =>
    have q : eval dark e (.app (.app h (tokenTm w i.1)) (tokenTm w i.2)) =
        eval dark e h (token w i.1) (token w i.2) :=
      congr (congrArg (eval dark e h) (eval_token e w i.1)) (eval_token e w i.2)
    rw [walkTm,eval]
    erw [q]
    apply congrArg (eval dark e h (token w i.1) (token w i.2))
    funext x
    apply (ih (extend x e) (ren shift s) (ren shift t) (ren shift h) (ren shift k) (save u i)).trans
    rw [weaken,weaken,weaken,weaken,eval_save]

theorem eval_action (e : Assignment Counts Γ) (B : Board (Fin d)) (P : Palette (Fin d))
    (w : Mode (Fin d)) (g : Fin d) (a) :
    eval dark e (actionTm B P w g a) = action B P w g a := by
  funext s t h k
  exact eval_walk (extend (a := Obs) k (extend (a := Child (Box d)) h
    (extend (a := Box d) t (extend (a := Box d) s e)))) B P w g a
    (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))) (.var (.vs .vz)) (.var .vz)
    ((g,g) :: P.pairs) (fun _ => .lam (.var .vz))

theorem eval_halt (e : Assignment Counts Γ) (B : Board (Fin d)) (w : Mode (Fin d))
    (g : Fin d) : eval dark e (haltTm B w) =
      fun (s : State d) (k : Model Obs) => k (done B w g s) := by
  funext s k
  exact congrArg k (eval_done (extend (a := Obs) k (extend (a := Box d) s e))
    B w g (.var (.vs .vz)))

end Matching.Adversary.Arena.Code
