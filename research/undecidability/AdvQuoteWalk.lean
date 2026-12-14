import AdvQuoteAnswer

/-! Quote a list of nested calls. The name of the most recent answer
at each requested pair is computed by a left fold. The output term is
then built from the inside out by a right fold over the same list. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}

abbrev Links (d : Nat) := Both d → Nat → Raw

def saveR (u : Links d) (i : Both d) (k : Nat) : Links d :=
  fun j n => if j = i then name k else u j n

def savesR (u : Links d) (l : List (Both d × Nat)) : Links d :=
  fun j n => l.foldl (fun v p => if j = p.1 then name p.2 else v) (u j n)

def wrapR (w : Mode (Fin d)) (h : Raw) (p : Both d × Nat) (v : Raw) :=
  app (app (app h (tokenR w p.1.1 p.2)) (tokenR w p.1.2 p.2)) (lam A v)

def walkR (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act)
    (k : Nat) (s t h z : Raw) (l : List (Both d)) (u : Links d) :=
  (l.zipIdx k).foldr (wrapR w h)
    (app z (joinR B P w a (k+l.length) s t (savesR u (l.zipIdx k))))

theorem raw_save (u : RepliesTm d Γ) (i : Both d) (e : Names Γ) :
    (fun j n => raw (save u i j) (add (name k) e) n) =
      saveR (fun j n => raw (u j) e n) i k := by
  funext j n
  unfold save Arena.Code.put saveR
  split
  · rfl
  · exact raw_shift _ _ _ _

theorem walkR_cons (B : Board (Fin d)) (P : Palette (Fin d))
    (w : Mode (Fin d)) (a : Act) (s t h z : Raw) (i : Both d) (l : List (Both d))
    (u : Links d) :
    walkR B P w a k s t h z (i :: l) u =
      wrapR w h (i,k) (walkR B P w a (k+1) s t h z l (saveR u i k)) := by
  rw [walkR,walkR,List.zipIdx_cons,List.foldr_cons,List.length_cons,
    show k + (l.length + 1) = k + 1 + l.length by omega]
  rfl

theorem raw_walk (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act)
    (s t : Var Γ (Box d)) (h : Var Γ (Child (Box d))) (z : Var Γ Obs)
    (l : List (Both d)) (u : RepliesTm d Γ) (e : Names Γ) :
    raw (walkTm B P w a (.var s) (.var t) (.var h) (.var z) l u) e k =
      walkR B P w a k (e s) (e t) (e h) (e z) l (fun j n => raw (u j) e n) := by
  induction l generalizing Γ k with
  | nil => exact congrArg (app (e z)) (raw_join B P w a s t u e)
  | cons i l ih =>
    have r := ih (k := k+1) (.vs s) (.vs t) (.vs h) (.vs z) (save u i) (add (name k) e)
    rw [raw_save] at r
    rw [walkR_cons,walkTm,raw,raw,raw,raw_token,raw_token]
    exact congrArg (wrapR w (e h) (i,k)) r

def actionR (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d))
    (g : Fin d) (a : Act) (k : Nat) :=
  lam (Box d) (lam (Box d) (lam (Child (Box d)) (lam Obs
    (walkR B P w a (k+4) (name k) (name (k+1)) (name (k+2)) (name (k+3))
      ((g,g) :: P.pairs) (fun _ => identityR)))))

def haltR (B : Board (Fin d)) (w : Mode (Fin d)) (k : Nat) :=
  lam (Box d) (lam Obs (app (name (k+1)) (doneR B w (k+2) (name k))))

theorem raw_action (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d))
    (g : Fin d) (a : Act) (e : Names Γ) :
    raw (actionTm B P w g a) e k = actionR B P w g a k := by
  rw [actionTm,raw,raw,raw,raw,raw_walk]
  rfl

theorem raw_halt (B : Board (Fin d)) (w : Mode (Fin d)) (e : Names Γ) :
    raw (haltTm B w) e k = haltR B w k := by
  rw [haltTm,raw,raw,raw,raw_done]
  rfl

end Matching.Adversary.Run.Print
