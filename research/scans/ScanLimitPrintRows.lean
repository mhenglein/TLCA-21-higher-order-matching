import ScanLimitPrintBase

/- Adapted from Takeshi Tsukada, hom-lean, Computability/Templates.lean,
https://github.com/agent-tsukada/hom-lean, CC BY 4.0
https://creativecommons.org/licenses/by/4.0/
Select programs with a shared parameter in place of fixed syntax strings. -/

namespace Matching.Scan.Limit.Printer

open HOM.Computability
open HOM.Computability.Printing (pull base_pull)
open HOM (Atom)
variable {E L : Type} {i : E → Data} {v : E → Render}
variable {a : L → Data} {labels : E → List L} {src dst test cand : E → L → Bool}

theorem pick {flag : E → Bool} (s : Effective i Data.bit flag) (f : Bool → E → Data)
    (h : ∀ b, Effective i id (f b)) :
    Effective i id (fun x => f (flag x) x) := by
  apply eff_congr (eff_cond s (h true) (h false))
  intro x
  cases flag x <;> rfl

theorem base (h : CanPrint i v) (ls : Effective i (Data.list a) labels) :
    Effective i (Data.list rowCode)
      (fun x => (HOM.Base.rows L).map (line (v x) (labels x))) := by
  rw [base_pull (fun _ : L => ())]
  simp only [List.map_map]
  apply Templates.static_list i rowCode (fun x q => line (v x) (labels x) (pull (fun _ => ()) q))
  intro q _
  exact line_eff (q := fun _ => pull (fun _ => ()) q) ls (h q.root)
    (h.move (eff_fst i a) (q.alloc ())) (h q.reader) (eff_const _ _ q.target)

theorem first (h : CanPrint i v) (ls : Effective i (Data.list a) labels)
    (s : Effective (pairCode i a) Data.bit (fun x => src x.1 x.2)) :
    Effective i rowCode (fun x => line (v x) (labels x) (Atom.firstRow (src x))) := by
  apply line_eff (q := fun x => Atom.firstRow (src x)) ls (h _) _ (h _) (eff_const _ _ true)
  let f := fun b => (Atom.firstRow (fun _ : Unit => b)).alloc ()
  exact pick s (fun b x => v x.1 (f b)) (fun b => h.move (eff_fst i a) (f b))

theorem nextRow (h : CanPrint i v) (ls : Effective i (Data.list a) labels) (ending : Bool)
    (s : Effective (pairCode i a) Data.bit (fun x => src x.1 x.2))
    (d : Effective (pairCode i a) Data.bit (fun x => dst x.1 x.2)) :
    Effective i rowCode (fun x =>
      line (v x) (labels x) (Atom.nextRow (src x) (dst x) ending)) := by
  apply line_eff (q := fun x => Atom.nextRow (src x) (dst x) ending) ls
    (h _) _ (h _) (eff_const _ _ true)
  let f := fun b c => (Atom.nextRow (fun _ : Unit => b) (fun _ => c) ending).alloc ()
  exact pick s (fun b x => v x.1 (f b (dst x.1 x.2))) fun b =>
    pick d (fun c x => v x.1 (f b c)) fun c => h.move (eff_fst i a) (f b c)

theorem orderRow (h : CanPrint i v) (ls : Effective i (Data.list a) labels)
    (s : Effective (pairCode i a) Data.bit (fun x => src x.1 x.2)) :
    Effective i rowCode (fun x => line (v x) (labels x) (Atom.ordRow (src x))) := by
  apply line_eff (q := fun x => Atom.ordRow (src x)) ls (h _) _ (h _) (eff_const _ _ true)
  let f := fun b => (Atom.ordRow (fun _ : Unit => b)).alloc ()
  exact pick s (fun b x => v x.1 (f b)) (fun b => h.move (eff_fst i a) (f b))

theorem gap (h : CanPrint i v) (ls : Effective i (Data.list a) labels) (empty : Bool)
    (s : Effective (pairCode i a) Data.bit (fun x => src x.1 x.2))
    (t : Effective (pairCode i a) Data.bit (fun x => test x.1 x.2))
    (c : Effective (pairCode i a) Data.bit (fun x => cand x.1 x.2)) :
    Effective i rowCode (fun x =>
      line (v x) (labels x) (Atom.gapRow empty (src x) (test x) (cand x))) := by
  apply line_eff (q := fun x => Atom.gapRow empty (src x) (test x) (cand x)) ls
    (h _) _ (h _) (eff_const _ _ true)
  let f := fun b j k => (Atom.gapRow empty (fun _ : Unit => b)
    (fun _ => j) (fun _ => k)).alloc ()
  exact pick s (fun b x => v x.1 (f b (test x.1 x.2) (cand x.1 x.2))) fun b =>
    pick t (fun j x => v x.1 (f b j (cand x.1 x.2))) fun j =>
      pick c (fun k x => v x.1 (f b j k)) fun k => h.move (eff_fst i a) (f b j k)

end Matching.Scan.Limit.Printer
