import QFEncode

/-! # Print the public prefix-code instance with one finite program -/

namespace Matching.Adversary.Five

open Source (Controller)
open Run (Builds Bit Series foldInput Words controllerCode output)
open Run.Print (Raw ty name encode app bApp bBind)
open Run.Tree (node nil)

variable {I : Type} {s : I → Raw} {c : I → Controller} {r : Rows c}

theorem print_types (h : Table s c) :
    Series s (fun i (p : Token (c i).machine) => ty (portTy p))
      (fun i => ports (c i).machine) := by
  apply port_series h _ (fun _ _ => ty StopOp)
  · exact fun _ _ => rfl
  · intro g b
    cases g
    · exact Builds.const _ (ty PutOp)
    · exact Builds.const _ (ty GetOp)
  · exact Builds.const _ (ty StopOp)

theorem print_goal (h : Table s c) :
    Builds s (fun i => ty (GoalTy (c i).machine)) := by
  let E := fun i (p : Token (c i).machine) => ty (portTy p)
  let env := foldInput s E (B := fun _ => Raw) (fun _ => id)
  have fields := Builds.input env
  have t := (print_types h).foldr (B := fun _ => Raw) (fun _ => id)
    (fun _ => ty OneChild) (fun i p v => node (E i p) v)
    (Builds.const _ _) (fields.right.right.node fields.right.left)
  exact t.congr (fun i => (raw_goal _ (ports (c i).machine)).symm)

theorem print_port (h : Table s c) (v : RowOK s c r) :
    Series s (fun i => portTree (c i).machine (r i))
      (fun i => ports (c i).machine) := by
  let q := fun j : Position c => j.1
  have a := Builds.input (PlaceInput s c)
  have table : Table (PlaceInput s c) (c ∘ q) := h.along q a.left
  have loc : Known (PlaceInput s c) (c := c ∘ q) (fun j => j.2) := a.right
  have ok := v.along q a.left
  apply port_series h _
    (fun i x => emitted (stopCode (singleFlag (r i) (.inl x))))
  · exact fun _ _ => rfl
  · intro g b
    cases g
    · exact move_build ok table loc false b (fun u => emitted (putCode u))
    · exact move_build ok table loc true b (fun u => emitted (getCode u))
  · exact single_build ok loc (fun u => emitted (stopCode u))

theorem print_call (h : Table s c) (v : RowOK s c r) :
    Builds s (fun i => (ports (c i).machine).foldl
      (fun u p => app u (portTree (c i).machine (r i) p)) (name 0)) := by
  let E := fun i => portTree (c i).machine (r i)
  let env := foldInput s E (B := fun _ => Raw) (fun _ => id)
  have fields := Builds.input env
  exact (print_port h v).foldl (B := fun _ => Raw) (fun _ => id) (fun _ => name 0)
    (fun i u p => app u (E i p)) (Builds.const _ _) (bApp fields.right.left fields.right.right)

theorem print_row (h : Table s c) (v : RowOK s c r) :
    Builds s (fun i => rowTree (c i).machine (r i)) := by
  have init := single_build v (startKnown h) (fun u => emitted (rootCode u))
  exact bBind Un (bBind Gnd (bApp init (print_call h v)))

theorem print_rows (h : Table s c) :
    Series s (fun i => rowTree (c i).machine) (fun i => rows (c i).size) := by
  apply row_series h
  · exact fun r ok => print_row h ok
  · have a := Builds.input (PlaceInput s c)
    let q := fun j : Position c => j.1
    have loc : Known (PlaceInput s c) (c := c ∘ q) (fun j => j.2) := a.right
    exact print_row (c := c ∘ q) (h.along q a.left) (.word (.state loc))

theorem print_lhs (h : Table s c) :
    Builds s (fun i => lhsTree (c i).machine) := by
  let E := fun i => rowTree (c i).machine
  let env := foldInput s E (B := fun _ => Raw) (fun _ => id)
  have fields := Builds.input env
  exact (print_rows h).foldr (B := fun _ => Raw) (fun _ => id)
    (fun _ => Run.Print.closed (Powers.numeral 2) 1) (fun i r v => productTree (E i r) v)
    (Builds.const _ _)
    (bApp (bApp (Builds.const _ (Run.Print.closed Powers.mult 1)) fields.right.right)
      fields.right.left)

theorem print_problem (h : Table s c) :
    Builds s (fun i => encode (equation (c i).machine)) := by
  have names := (print_goal h).node (Builds.const _ nil)
  have right := Builds.const s (Run.Print.closed (Powers.numeral 2) 0)
  have left := print_lhs h
  exact (names.node ((Builds.const _ (ty Ch)).node (left.node right))).congr
    (fun i => (raw_problem (c i).machine).symm)

theorem print_equation : Words controllerCode (fun c => output (equation c.machine)) :=
  Run.outputProgram (q := fun c : Controller => equation c.machine)
    (print_problem (c := id) (Builds.input controllerCode))

end Matching.Adversary.Five
