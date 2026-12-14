import FixedRestrictions

/-! Literal binary output of the abstraction map. De Bruijn indices
of the two new variables increase at every nested source binder. -/
namespace Matching.Fixed.Print

open Scan (GT GV GTm O D P mono term ix ty)
open HOM.Surface (Tree erase index feed)
open HOM.BinarySyntax (Shape termShape typeShape)
open HOM.Computability
open HOM.Computability.Printing (Bits emit emit_node node application bitsCode)
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
open TypedSpines (arrows)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty} {g ts : List GT} {a b : GT} {L : Type}

def bindBits (s t : Bits) := node (emit (.leaf 4)) (node s t)

def bound : Nat → HOM.Surface.Tree → Bits
  | _, .var i => emit (termShape (.var i))
  | k, .a => emit (termShape (.var k))
  | k, .c => emit (termShape (.var (k+1)))
  | k, .app t u => application (bound k t) (bound k u)
  | k, .lam s t => bindBits (emit (typeShape s)) (bound (k+1) t)

def quoteArg (t : GTm g a) := bound 1 (erase t)

theorem put_app (f : Tm Γ (S ⇒ T)) (v : Tm Γ S) :
    emit (term (.app f v)) = application (emit (term f)) (emit (term v)) := by
  simp only [term,emit_node,application]

theorem put_lam (w : Tm (S :: Γ) T) :
    emit (term (.lam w)) = bindBits (emit (ty S)) (emit (term w)) := by
  simp only [term,emit_node,bindBits]

theorem put_abstract (t : GTm g a) (x : Var Γ O) (f : Var Γ D) (ρ : Vars g Γ)
    (p : ix f = ix x + 1) (e : ∀ {b} (i : GV g b), ix (ρ i) = index i) :
    emit (term (abstractAt t x f ρ)) = bound (ix x) (erase t) := by
  induction t generalizing Γ with
  | var i => rw [abstractAt,term,e]; rfl
  | a => rfl
  | c => change emit (.node (.leaf 0) (.leaf (ix f))) = _; rw [p]; rfl
  | app _ _ l r =>
    erw [abstractAt,put_app,l _ _ _ p e,r _ _ _ p e]
    rfl
  | lam t ih =>
    erw [abstractAt,put_lam,Scan.mono_code,ih]
    · rfl
    · exact congrArg Nat.succ p
    · intro _ j
      cases j with
      | z => rfl
      | s i => exact congrArg Nat.succ (e i)

theorem put_body (t : GTm [a] .o) : emit (term (body t)) = quoteArg t := by
  apply put_abstract _ _ _ _ rfl
  intro _ j
  cases j with
  | z => rfl
  | s i => cases i

theorem arg_app (t : GTm g (.arr a b)) (u : GTm g a) :
    quoteArg (.app t u) = application (quoteArg t) (quoteArg u) := rfl

theorem arg_closed (t : GTm [] a) (ρ : GroundConversion.Ren [] g) :
    quoteArg (GroundConversion.ren t ρ) = quoteArg t := by
  unfold quoteArg
  rw [HOM.Surface.erase_ren t _ (fun i => nomatch i)]

def spine (ls : List L) (q : HOM.Query L) : Bits :=
  let root := application (emit (termShape (.var 0))) (quoteArg q.root)
  application (ls.foldl (fun h l => application h (quoteArg (q.alloc l))) root)
    (quoteArg q.reader)

theorem put_feed (q : HOM.Query L) (ls : List L) (t : GTm g (arrows (HOM.tail ls))) :
    quoteArg (feed t (q.tailInputs ls)) =
    application (ls.foldl (fun h l => application h (quoteArg (q.alloc l))) (quoteArg t))
      (quoteArg q.reader) := by
  induction ls with
  | nil => exact (arg_app ..).trans (congrArg (application _) (arg_closed q.reader _))
  | cons l ls ih =>
    change GTm g (.arr HOM.A (arrows (HOM.tail ls))) at t
    change quoteArg (feed (.app t (GroundConversion.ren (q.alloc l) _)) (q.tailInputs ls)) = _
    rw [ih,arg_app]
    erw [arg_closed]
    rfl

theorem put_spine (ls : List L) (q : HOM.Query L) :
    quoteArg (HOM.Surface.left (q.row ls)) = spine ls q := by
  change quoteArg (feed (.app (.var .z) (GroundConversion.ren q.root _)) (q.tailInputs ls)) = _
  rw [put_feed,arg_app]
  erw [arg_closed]
  rfl

end Matching.Fixed.Print
