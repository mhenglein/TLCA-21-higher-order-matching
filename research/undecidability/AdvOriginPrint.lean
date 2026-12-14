import AdvOriginQueue
import AdvPrintFixed

/-! The single-occurrence printer binds its input at level four.
    The entire closed query therefore begins at level five. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}
variable {x y : Channel (width c)} {u' : ∀ i, Both (width c i) → Raw}
open Colours (Hue)
variable {z : I → Raw} {mode : Modes (width c)}
open Probe.Level (one two)
variable {r : Rows c}

def finalRead := lam C (app (name 3) (app (app (name 5) (name 1)) (name 2)))

def wrapCall (t : Ty) (q : Raw) :=
  lam U (lam o (lam (o ⇒ Ans)
    (app (name 0) (lam t (app (app q (name 4)) finalRead)))))

theorem raw_subject (q : Tm [] (Origin.Reader a C)) :
    raw (Origin.subject q) (env 0) 1 = wrapCall a (closed q 5) := by
  unfold Origin.subject
  simp only [raw,raw_closed]
  rfl

theorem bWrapSole {t : I → Ty} (a : Builds s (fun i => ty (t i))) (q : Builds s f) :
    Builds s (fun i => wrapCall (t i) (f i)) :=
  bBind U (bBind o (bBind (o ⇒ Ans) (bApp (Builds.const _ (name 0))
    (bLam a (bApp (bApp q (Builds.const _ (name 4))) (Builds.const _ finalRead))))))

def requestR (c : Controller) := Origin.packet (arena c) (palette c)

theorem read_packet (t : Tm [a] Target) :
    closed (.lam t) 5 = lam a (raw t (env 5) 6) := by
  unfold closed
  rw [raw]
  have e : @add [] a (name 5) (env 0) = @env [a] 5 := by
    funext _ i
    cases i with
    | vz => rfl
    | vs i => cases i
  rw [e]

theorem bRequest (h : Control s c) :
    Builds s (fun i => closed (requestR (c i)) 5) := by
  have q := (bCompact (bScript 5 h)).congr (fun i => (raw_collect 5 (c i) _).symm)
  exact (bLam (bUnknown (controlWidth h)) q).congr (fun i =>
    (read_packet (Pack.collect (arena (c i)) (palette (c i)) (Pack.script _ _))).symm)

theorem bSole (h : Control s c) :
    Builds s (fun i => encode (Origin.single (c i).machine)) := by
  have t := bUnknown (controlWidth h)
  have r := Builds.const s (ty Ans)
  have names := ((t.node r).node r).node (Builds.const _ nil)
  have l := (bWrapSole t (bRequest h)).congr (fun i => (raw_subject (requestR (c i))).symm)
  exact names.node ((Builds.const _ (ty Pack.Result)).node
    (l.node (Builds.const _ (closed Pack.answer2 0))))

end Matching.Adversary.Run.Print
