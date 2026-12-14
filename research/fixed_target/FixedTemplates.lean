import FixedFormat

/-! Finite lookup suffices for the terms under the two new binders.
We follow the organization of Tsukada's Computability.Templates, with
different templates and one output factor per row. -/
namespace Matching.Fixed.Print

open Scan (GT GV GTm O D P mono term ix ty)
open HOM.Surface (erase index feed)
open HOM.BinarySyntax (Shape termShape typeShape)
open HOM.Computability
open HOM.Computability.Printing (Bits emit emit_node node application bitsCode)
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
open TypedSpines (arrows)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty} {g ts : List GT} {a b : GT} {L : Type}
open HOM.Computability.Printing (tyPrefix eff_app eff_node eff_foldr pull base_pull eff_type)
open HOM.Computability.Alphabet (Mark marks view eff_marks)
variable {E : Type} {e : E → Data} {i : L → Data} {labels : E → List L}

theorem eff_bind {t u : E → Bits} (a : Effective e bitsCode t) (b : Effective e bitsCode u) :
    Effective e bitsCode (fun x => bindBits (t x) (u x)) :=
  eff_node (eff_const _ _ _) (eff_node a b)

theorem eff_factor (q : E → HOM.Query L) (ls : Effective e (Data.list i) labels)
    (base : Effective e bitsCode (fun x => quoteArg (q x).root))
    (action : Effective (pairCode e i) bitsCode (fun x => quoteArg ((q x.1).alloc x.2)))
    (last : Effective e bitsCode (fun x => quoteArg (q x).reader))
    (want : Effective e Data.bit (fun x => (q x).target)) :
    Effective e bitsCode (fun x => rowCode (labels x) (q x)) := by
  have state := eff_snd e (pairCode bitsCode i)
  have next := eff_comp (eff_prod (eff_fst e _) (eff_second state)) action
  have initial := eff_app (eff_const _ _ (emit (termShape (.var 0)))) base
  have loop := eff_foldl (op := fun x acc l => application acc (quoteArg ((q x).alloc l)))
    e i bitsCode (eff_app (eff_first state) next) ls initial (eff_id _)
  have applied := eff_app (eff_bind (eff_type ls) (eff_app loop last)) (eff_const _ _ insert)
  have v := eff_bind (eff_const _ _ (emit (ty D))) (eff_bind (eff_const _ _ (emit (ty O))) applied)
  exact eff_cond want v (eff_app (eff_const _ _ _) v)

theorem eff_base (ls : Effective e (Data.list i) labels) :
    Effective e (Data.list bitsCode) (fun x => (HOM.Base.rows L).map (rowCode (labels x))) := by
  rw [base_pull (fun _ : L => ())]
  simp only [List.map_map]
  apply Templates.static_list e bitsCode (fun x q => rowCode (labels x) (pull (fun _ => ()) q))
  intro q _
  exact eff_factor (fun _ => pull (fun _ => ()) q) ls
    (eff_const _ _ _) (eff_const _ _ (quoteArg (q.alloc ()))) (eff_const _ _ _) (eff_const _ _ _)

def Enabled (e : E → Data) (i : L → Data) (f : E → L → Bool) :=
  Effective (pairCode e i) Data.bit (fun x => f x.1 x.2)

variable {s t u : E → L → Bool}

theorem eff_first_row (ls : Effective e (Data.list i) labels) (a : Enabled e i s) :
    Effective e bitsCode (fun x => rowCode (labels x) (HOM.Atom.firstRow (s x))) := by
  apply eff_factor (fun x => HOM.Atom.firstRow (s x)) ls (eff_const _ _ _) _
    (eff_const _ _ _) (eff_const _ _ _)
  exact Templates.lookup1 bitsCode
    (fun b => quoteArg ((HOM.Atom.firstRow (fun _ : Unit => b)).alloc ())) a

theorem eff_next_row (ls : Effective e (Data.list i) labels) (last : Bool)
    (a : Enabled e i s) (b : Enabled e i t) :
    Effective e bitsCode (fun x => rowCode (labels x) (HOM.Atom.nextRow (s x) (t x) last)) := by
  apply eff_factor (fun x => HOM.Atom.nextRow (s x) (t x) last) ls (eff_const _ _ _) _
    (eff_const _ _ _) (eff_const _ _ _)
  exact Templates.lookup2 bitsCode (fun v w =>
    quoteArg ((HOM.Atom.nextRow (fun _ : Unit => v) (fun _ => w) last).alloc ())) a b

theorem eff_order_row (ls : Effective e (Data.list i) labels) (a : Enabled e i s) :
    Effective e bitsCode (fun x => rowCode (labels x) (HOM.Atom.ordRow (s x))) := by
  apply eff_factor (fun x => HOM.Atom.ordRow (s x)) ls (eff_const _ _ _) _
    (eff_const _ _ _) (eff_const _ _ _)
  exact Templates.lookup1 bitsCode
    (fun b => quoteArg ((HOM.Atom.ordRow (fun _ : Unit => b)).alloc ())) a

theorem eff_gap_row (ls : Effective e (Data.list i) labels) (z : Bool)
    (a : Enabled e i s) (b : Enabled e i t) (c : Enabled e i u) :
    Effective e bitsCode (fun x => rowCode (labels x) (HOM.Atom.gapRow z (s x) (t x) (u x))) := by
  apply eff_factor (fun x => HOM.Atom.gapRow z (s x) (t x) (u x)) ls (eff_const _ _ _) _
    (eff_const _ _ _) (eff_const _ _ _)
  exact Templates.lookup3 bitsCode (fun v w j =>
    quoteArg ((HOM.Atom.gapRow z (fun _ : Unit => v) (fun _ => w) (fun _ => j)).alloc ())) a b c

end Matching.Fixed.Print
