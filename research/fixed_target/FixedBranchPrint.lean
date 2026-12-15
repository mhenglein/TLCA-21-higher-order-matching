import FixedBranchProjection

/-! # Printing the extra rows and packing the equation -/
namespace Matching.Fixed.Functional.Branch
open Scan (GT GV GTm mono O D N One term ty)
open HOM.Surface (Tree erase)
open HOM.Unary
open HOM.PCP (Input alphabet)
open HOM.BinarySyntax (typeShape termShape)
open HOM.Computability
open HOM.Computability.Printing (Bits bitsCode application emit node eff_node emit_node eff_app eff_foldr)
open HOM.Computability.Alphabet (inputCode eff_marks marks)
open TypedSpines (arrows)
open Print (bindBits bound eff_bind put_app put_lam)
variable {L V : Type} {s : V → Data} {g : List GT} {t : GT}

def repeatArg (n : Nat) (v u : Bits) : Bits :=
  (List.range n).foldl (fun b _ => application b u) v

theorem step_repeat (n : Nat) (v u : Bits) :
    repeatArg (n+1) v u = repeatArg n (application v u) u := by
  have any (xs ys : List Nat) (h : xs.length = ys.length) (b : Bits) :
      xs.foldl (fun b _ => application b u) b = ys.foldl (fun b _ => application b u) b := by
    induction xs generalizing ys b with
    | nil => cases ys <;> first | rfl | contradiction
    | cons i xs ih =>
      cases ys with
      | nil => contradiction
      | cons j ys => exact ih _ (Nat.succ.inj h) _
  exact any (List.range (n+1)) (0 :: List.range n) (by simp) _

theorem eff_repeat {v : Input → Bits} (h : Effective inputCode bitsCode v) (u : Bits) :
    Effective inputCode bitsCode (fun i => repeatArg (alphabet i).length (v i) u) := by
  have last := eff_snd unitCode (pairCode bitsCode Data.nat)
  exact eff_foldl (op := fun _ b _ => application b u) unitCode Data.nat bitsCode
    (eff_app (eff_first last) (eff_const _ _ _)) (eff_range count_labels) h (eff_const _ _ ())

theorem put_ask (k : Nat) (ls : List L) (v : GTm g (arrows (HOM.tail ls))) (u : GTm g HOM.A)
    (r : GTm g HOM.R) :
    closed k (ask ls v u r) =
      application (repeatArg ls.length (closed k v) (closed k u)) (closed k r) := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    rw [List.length_cons,step_repeat,ask,ih]
    rfl

theorem put_new (k : Nat) (ls : List L) (v : GTm g (arrows (rest ls))) (u : GTm g HOM.Unary.E)
    (r : GTm g HOM.Unary.F) :
    closed k (askNew ls v u r) =
      application (repeatArg ls.length (closed k v) (closed k u)) (closed k r) := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    rw [List.length_cons,step_repeat,askNew,ih]
    rfl

theorem closed_extra (q : Guard) :
    Effective inputCode bitsCode (fun i => closed 0 (extra (alphabet i) q)) := by
  let root := application (closed 3 (q.root (g := []))) (varBits 2)
  let start := fun i : Input => application
    (application (closed 3 (project (g := []) (alphabet i))) (varBits 1)) root
  have head : Effective inputCode bitsCode start :=
    eff_app (eff_app (x_term (g := []) 3) (eff_const _ _ _)) (eff_const _ _ _)
  have body := eff_app (eff_repeat head (closed 3 (q.alloc (g := []))))
    (eff_const _ _ (application (application (closed 3 (q.rd (g := []))) (varBits 2)) (varBits 0)))
  have shell := eff_const inputCode bitsCode
    (application (closed 2 (q.shell (g := []))) (varBits 1))
  apply eff_congr (eff_bind (eff_const _ _ (emit (typeShape H))) (eff_bind x_type
    (eff_app shell (eff_bind (eff_const _ _ (emit (typeShape .o))) body))))
  intro i
  let ls := alphabet i
  have project_same :
      closed 3 (project (g := []) ls) = closed 3 (project (g := [.o,X ls,H]) ls) := by
    have t := congrArg Prod.snd
      ((print_rest (g := [HOM.D,X ls]) ls 5 0).symm.trans
       (print_rest (g := [HOM.D,X ls,.o,X ls,H]) ls 5 0))
    exact congrArg (fun b => bindBits (emit (typeShape (X ls))) (bindBits (emit (typeShape HOM.D))
      (application b (application (varBits 1) (application (closed 5 (enc (g := []))) (varBits 0)))))) t
  unfold start
  rw [project_same]
  conv =>
    rhs
    unfold extra
    rw [closed_lam,closed_lam,closed_app]
    arg 2
    rw [closed_lam,put_ask]
  cases q with
  | ret j | wrap j => cases j <;> rfl
  | _ => rfl

theorem closed_level (q : HOM.Branch) :
    Effective inputCode bitsCode (fun i => closed 0 (level (alphabet i) q)) := by
  let init := application (varBits 0) (application (closed 2 (fire (g := []) q)) (varBits 1))
  have body := eff_app (eff_repeat (eff_const _ _ init) (closed 2 (straight (g := []))))
    (eff_const _ _ (closed 2 (HOM.Unary.finish (g := []))))
  apply eff_congr (eff_bind (eff_const _ _ (emit (typeShape H))) (eff_bind x_type body))
  intro i
  conv =>
    rhs
    unfold level
    rw [closed_lam,closed_lam,put_new]
  cases q <;> rfl


theorem pattern_type : Effective inputCode bitsCode
    (fun p => emit (ty (New (Pattern (alphabet p))))) := by
  apply eff_new
  apply eff_congr (eff_node (eff_const _ _ (emit (typeShape H)))
    (eff_node x_type (eff_const _ _ (emit (typeShape .o)))))
  intro p
  simp only [typeShape,emit_node]

/-- Erasing two fixed outer binders leaves one constant expression.
Its variables have the same indices for every alphabet. -/
def inner : HOM.BinarySyntax.Shape → Bits
  | .node _ (.node _ (.node _ (.node _ b))) => emit b
  | _ => []

theorem print_dispatch : Effective inputCode bitsCode
    (fun p => emit (term (dispatch (alphabet p)))) := by
  apply eff_congr (eff_bind pattern_type (eff_bind input_type
    (eff_const _ _ (inner (term (dispatch ([] : List Unit)))))))
  intro i
  symm
  erw [dispatch,put_lam,put_lam]
  rfl

theorem print_add {v : ∀ i : Input, GTm [] (Pattern (alphabet i))}
    (h : Effective inputCode bitsCode (fun p => closed 0 (v p))) :
    Effective inputCode bitsCode (fun p => emit (term (add (alphabet p) (v p)))) := by
  apply eff_congr (eff_app (eff_app print_dispatch (eff_witness h)) (eff_const _ _ (varBits 0)))
  intro i
  rw [add,put_app,put_app,Scan.shift_code,Scan.shift_code]
  rfl

theorem print_extras : Effective inputCode (Data.list bitsCode)
    (fun p => ((extras (alphabet p)).map (add (alphabet p))).map (fun s => emit (term s))) := by
  have a := Templates.static_list inputCode bitsCode
    (fun i q => emit (term (add (alphabet i) (extra (alphabet i) q)))) guards
    (fun q _ => print_add (v := fun i => extra (alphabet i) q) (closed_extra q))
  have b := Templates.static_list inputCode bitsCode
    (fun i q => emit (term (add (alphabet i) (level (alphabet i) q)))) HOM.branches
    (fun q _ => print_add (v := fun i => level (alphabet i) q) (closed_level q))
  apply eff_congr (eff_append a b)
  intro p; simp only [extras,List.map_append,List.map_map,Function.comp_def]

theorem print_projectFn : Effective inputCode bitsCode
    (fun p => emit (term (projectFn (alphabet p)))) := by
  have w := eff_witness (v := fun i => project (g := []) (alphabet i)) (x_term 0)
  have arg := eff_const inputCode bitsCode
    (application (application (varBits 2) (varBits 1)) (varBits 0))
  have code := eff_app (eff_app (eff_app w (eff_const _ _ (varBits 1)))
    (eff_const _ _ (varBits 0))) arg
  apply eff_congr (eff_bind input_type
    (eff_bind (eff_const _ _ (emit (ty D))) (eff_bind (eff_const _ _ (emit (ty O))) code)))
  intro p
  symm
  erw [projectFn,put_lam,put_lam,put_lam,put_app,put_app,put_app,Scan.shift_code]
  rfl

def includeLine (u p f : Bits) :=
  application (emit (term showFactor)) (application (bindBits u f) (application p (varBits 0)))

theorem put_line (ls : List L) (r : HOM.Row (HOM.parameters ls)) :
    emit (term (line ls r)) = includeLine (emit (ty (New (Y ls))))
      (emit (term (projectFn ls))) (Print.encodeFactor r) := by
  erw [line,put_app,Scan.shift_code,put_app,Scan.shift_code,put_lam (factor r),put_app,Scan.shift_code]
  rfl

theorem map_lines (ls : List L) (rs : List (HOM.Row (HOM.parameters ls))) :
    (rs.map Print.encodeFactor).map
      (includeLine (emit (ty (New (Y ls)))) (emit (term (projectFn ls)))) =
    (rs.map (line ls)).map (fun s => emit (term s)) := by
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun r _ => (put_line _ r).symm)

theorem print_old : Effective inputCode (Data.list bitsCode)
    (fun p => ((HOM.PCP.reduce p).equations.map (line (alphabet p))).map (fun s => emit (term s))) := by
  have inputs := eff_fst inputCode bitsCode
  have f := eff_snd inputCode bitsCode
  have step := eff_app (eff_const _ _ (emit (term showFactor)))
    (eff_app (eff_bind (eff_comp inputs y_type) f)
      (eff_app (eff_comp inputs print_projectFn) (eff_const _ _ (varBits 0))))
  apply eff_congr (eff_map (op := fun p => includeLine (emit (ty (New (Y (alphabet p)))))
    (emit (term (projectFn (alphabet p))))) inputCode bitsCode bitsCode step
      Print.print_lines (eff_id _))
  intro p
  rw [← Print.put_lines]
  exact map_lines (alphabet p) (HOM.PCP.reduce p).equations


def attach (v z : Bits) :=
  application (application (emit (term Child.combine))
    (application (emit (term Child.kill)) v)) z

theorem put_pack {Γ : Ctx} (rs : List (Tm Γ Child.Row)) :
    emit (term (Child.pack rs)) =
      (rs.map (fun s => emit (term s))).foldr attach (emit (term Child.J)) := by
  induction rs with
  | nil =>
    change emit (term (sub empty Child.J (Γ := []) (Δ := Γ))) = _
    rw [Scan.shift_code]
    rfl
  | cons v rs ih =>
    change emit (term (Child.product (Child.erase v) (Child.pack rs))) = _
    rw [Child.product,Child.erase,put_app,put_app,Scan.shift_code,put_app,Scan.shift_code,ih]
    rfl

theorem print_lhs : Effective inputCode bitsCode (fun p => emit (term (lhs p))) := by
  have data := eff_snd unitCode (pairCode bitsCode bitsCode)
  have step := eff_app (eff_app (eff_const _ _ (emit (term Child.combine)))
    (eff_app (eff_const _ _ (emit (term Child.kill))) (eff_second data))) (eff_first data)
  have program := eff_foldr (op := fun _ => attach) unitCode bitsCode bitsCode step
    (eff_append print_extras print_old) (eff_const _ _ (emit (term Child.J))) (eff_const _ _ ())
  apply eff_congr program
  intro p
  rw [lhs,put_pack]
  unfold setOfRows
  rw [List.map_append]

theorem print_equation : Effective inputCode bitsCode (fun p => Scan.bits (equation p)) := by
  have ctx := eff_node input_type (eff_const _ _ (emit (.leaf 0)))
  have body := eff_node print_lhs (eff_const _ _ (emit (term Child.J)))
  apply eff_congr (eff_node ctx (eff_node (eff_const _ _ (emit (ty Child.P))) body))
  intro p
  simp only [equation,Scan.bits,Scan.shape,Scan.context,emit_node]

end Matching.Fixed.Functional.Branch
