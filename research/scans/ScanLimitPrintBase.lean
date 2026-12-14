import ScanPrintRows

namespace Matching.Scan.Limit

open HOM.Computability
open HOM (Inputs Query)
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (marks view marks_eq)
open HOM.Computability.Printing (pull base_pull)

/-- The output for a closed argument can depend on its type. -/
abbrev Render := ∀ {a : GT}, GTm [] a → Data

def outputs (v : Render) : {ts : List GT} → Inputs ts → List Data
  | _, .nil => []
  | _, .cons t us => v t :: outputs v us

def render (v : Render) (m : HOM.Matching) : List (List Data × Bool) :=
  m.equations.map fun r => (outputs v r.args,r.target)

namespace Printer

variable {E L : Type} {i : E → Data} {v : E → Render}

abbrev rowCode := pairCode (Data.list id) Data.bit

def line (v : Render) (ls : List L) (q : Query L) : List Data × Bool :=
  (v q.root :: (ls.map (fun j => v (q.alloc j)) ++ [v q.reader]),q.target)

theorem tail (v : Render) (ls : List L) (q : Query L) :
    outputs v (q.tailInputs ls) = ls.map (fun j => v (q.alloc j)) ++ [v q.reader] := by
  induction ls with
  | nil => rfl
  | cons j ls ih => exact congrArg (List.cons (v (q.alloc j))) ih

theorem system (v : Render) (ls : List L) (n : ls ≠ []) (as : List (HOM.Atom L)) :
    render v (HOM.system ls n as) =
      (HOM.Base.rows L ++ as.map HOM.Atom.compile).map (line v ls) := by
  unfold render HOM.system
  rw [List.map_map]
  apply List.map_congr_left
  intro q _
  exact congrArg (fun zs => (v q.root :: zs,q.target)) (tail v ls q)

theorem reindex {K : Type} (v : Render) (ls : List K) (f : K → L) (q : Query L) :
    line v ls (pull f q) = line v (ls.map f) q := by
  simp [line,pull,List.map_map,Function.comp_def]

/- Use the reindexing from Takeshi Tsukada, hom-lean, Computability/PCPPrinter.lean,
https://github.com/agent-tsukada/hom-lean, CC BY 4.0
https://creativecommons.org/licenses/by/4.0/
Here the values for individual arguments stay separate. -/
theorem rows (v : Render) (p : Input) :
    render v (reduce p) = (HOM.Base.rows Alphabet.Mark ++
      (PCPPrinter.atoms p).map HOM.Atom.compile).map (line v (marks p)) := by
  unfold reduce
  erw [system]
  rw [← PCPPrinter.atoms_eq p,base_pull (@view p),← marks_eq p]
  simp only [List.map_append,List.map_map,Function.comp_def,PCPPrinter.compile_pull,reindex]

/-- Only fixed closed terms need individual programs. -/
def CanPrint (i : E → Data) (v : E → Render) :=
  ∀ {a : GT} (t : GTm [] a), Effective i id (fun e => v e t)

theorem CanPrint.move {X : Type} {j : X → Data} {f : X → E}
    (h : CanPrint i v) (a : Effective j i f) : CanPrint j (fun x => v (f x)) :=
  fun t => eff_comp a (h t)

theorem line_eff {a : L → Data} {labels : E → List L} {q : E → Query L}
    (ls : Effective i (Data.list a) labels)
    (r : Effective i id (fun x => v x (q x).root))
    (m : Effective (pairCode i a) id (fun x => v x.1 ((q x.1).alloc x.2)))
    (d : Effective i id (fun x => v x (q x).reader))
    (b : Effective i Data.bit (fun x => (q x).target)) :
    Effective i rowCode (fun x => line (v x) (labels x) (q x)) := by
  have fields := eff_map (op := fun x j => v x ((q x).alloc j)) i a id m ls (eff_id i)
  exact eff_prod (eff_cons r (eff_append fields (eff_cons d (eff_const _ _ [])))) b

end Printer
end Matching.Scan.Limit
