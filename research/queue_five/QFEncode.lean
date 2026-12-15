import AdvQuote
import QFSelect

/-! # Exact tree code of the typed matching equation

X has level 0. Inside a row, f and x have levels 1 and 2.
The closed templates are inserted at level 3. The product and
the final factor are inserted at level 1, the target at level 0.
-/

namespace Matching.Adversary.Five

open Run.Print (ty name app lam add env raw encode Names Raw)
open Run.Tree (node nil)

variable {m : Nat} (M : Queue.Machine m) {Γ : Ctx} {a : Ty}

def emitted (c : Template a) : Raw :=
  app (app (Run.Print.closed c.term 3) (name 1)) (name 2)

def inRowNames (Γ : Ctx) : Names (InRow Γ) := add (name 2) (add (name 1) (env 0))

theorem raw_template (c : Template a) (Γ : Ctx) :
    raw (specialize (Γ := Γ) c).term (inRowNames Γ) 3 = emitted c := by
  have h := Run.Print.raw_ren c.term (nilRen (Γ := InRow Γ)) (inRowNames Γ)
    (env 0) (fun j => nomatch j) 3
  exact congrArg (fun v => app (app v (name 1)) (name 2)) h

def portTree (r : Row m) (p : Token M) := emitted (template M r p)

theorem raw_feed (r : Row m) (l : Alphabet M) (x : Piece (InRow Γ) (unknown l)) :
    raw (feed M r l x).term (inRowNames Γ) 3 =
      l.foldl (fun u p => app u (portTree M r p)) (raw x.term (inRowNames Γ) 3) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [feed,ih,List.foldl_cons]
    have h := raw_template (template M r p) Γ
    exact congrArg (fun v => l.foldl (fun u q => app u (portTree M r q))
      (app (raw x.term (inRowNames Γ) 3) v)) h

def rowTree (r : Row m) : Raw :=
  lam Un (lam Gnd (app (emitted (startCode M r))
    ((ports M).foldl (fun u p => app u (portTree M r p)) (name 0))))

theorem raw_row (r : Row m) : raw (row M r).term (env 0) 1 = rowTree M r := by
  have a := raw_template (startCode M r) (Only M)
  have b := raw_feed M r (ports M) (hole M)
  exact congr (congrArg (fun u v => lam Un (lam Gnd (app u v))) a) b

def productTree (u v : Raw) :=
  app (app (Run.Print.closed Powers.mult 1) u) v

def lhsTree : Raw :=
  (rows m).foldr (fun r v => productTree (rowTree M r) v)
    (Run.Print.closed (Powers.numeral 2) 1)

theorem raw_factors (l : List (Row m)) :
    raw (combine (l.map (fun r => (row M r).term))) (env 0) 1 =
      l.foldr (fun r v => productTree (rowTree M r) v)
        (Run.Print.closed (Powers.numeral 2) 1) := by
  induction l with
  | nil => rfl
  | cons r l ih => exact congr (congrArg productTree (raw_row M r)) ih

theorem raw_goal (l : Alphabet M) : ty (unknown l) =
    l.foldr (fun p v => node (ty (portTy p)) v) (ty OneChild) := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (node (ty (portTy p))) ih

theorem raw_problem : encode (equation M) =
    node (node (ty (GoalTy M)) nil)
      (node (ty Ch) (node (lhsTree M) (Run.Print.closed (Powers.numeral 2) 0))) :=
  congrArg (fun v => node (node (ty (GoalTy M)) nil)
    (node (ty Ch) (node v (Run.Print.closed (Powers.numeral 2) 0)))) (raw_factors M (rows m))

end Matching.Adversary.Five
