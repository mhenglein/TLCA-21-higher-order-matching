import FixedBranchLink

/-! # Reusing the entire printed list of source rows

Testing each factor at the constant success function suffices
for a positive canonical solution. In the converse it recovers
all queries whose successor only occurs in the literal c a.
FixedBranchTests covers every exception, including the zero row. -/
namespace Matching.Fixed.Functional.Branch
open Adversary.Powers (Counts dark nil)
open Adversary.Trim (C one)
open Scan (N GT GV GTm O D One mono)
open GroundConversion (ev emptyEnv)
open HOM.Unary
open HOM.TwoValued (check_app)
open HOM.PCP (Input Solution)
open Child (Row P J goal green pin read)
variable {Γ : Ctx} {S : Ty} {K : Nat → Type} {g : List GT} {t : GT} {L : Type}

def projectFn (ls : List L) : Tm [] (T ls ⇒ New (Y ls)) :=
  .lam (.lam (.lam
    (.app (.app (.app (sub empty (witness (project ls))) (.var (.vs .vz))) (.var .vz))
      (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz)))))

def showFactor : Tm [] (C ⇒ Row) :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz))) markerFn) (.var (.vs .vz)))))

def line (ls : List L) (r : HOM.Row (HOM.parameters ls)) : Tm [T ls] Row :=
  .app (sub empty showFactor) (.app (sub empty (.lam (factor r)))
    (.app (sub empty (projectFn ls)) (.var .vz)))

theorem project_value (ls : List L) (w : Tm [] (T ls)) (W : Constants K) (z : Assignment K [])
    (f : K 0 → K 0) (b : K 0) :
    eval W z (.app (projectFn ls) w) f b =
    eval W z (witness (project ls)) f b (eval W z w f b) := by
  let p : Assignment K [O,D,T ls] := extend (a := O) b (extend (a := D) f (extend (eval W z w) z))
  change eval W p (sub empty (witness (project ls))) f b (eval W z w f b) = _
  erw [closed_value W p _ z]

theorem project_witness (ls : List L) (v : GTm [] (X ls)) (W : Constants K)
    (z : Assignment K []) :
    eval W z (.app (projectFn ls) (witness v)) = eval W z (witness (lower ls v)) := by
  funext f b
  exact project_value ls (witness v) W z f b

theorem push_eval (s : Tm [S] C) (w : Tm [] S) (W : Constants K) (z : Assignment K []) :
    eval W z (sub (push w empty) s) = eval W z (.lam s) (eval W z w) := by
  rw [eval_sub]
  have e : (fun {a} (i : Var [S] a) => eval W z (push w empty i)) = @extend [] S K (eval W z w) z := by
    funext _ i
    cases i with
    | vz => rfl
    | vs i => cases i
  rw [e]
  rfl

theorem line_value (ls : List L) (r : HOM.Row (HOM.parameters ls)) (w : Tm [] (T ls))
    (W : Constants K) (z : Assignment K []) (h : (K 0 → K 0) → K 0) (b : K 0) :
    eval W z (sub (push w empty) (line ls r)) b h =
    eval W z (sub (push (.app (projectFn ls) w) empty) (factor r)) (fun _ => h id) b := by
  rw [push_eval]
  unfold line
  rw [sub,sub,sub,weaken_close,weaken_close,sub,weaken_close,push]
  rfl

theorem line_front (ls : List L) (r : HOM.Row (HOM.parameters ls)) (v : GTm [] (X ls))
    (h : r.Holds (lower ls v)) :
    Conv (sub (push (witness v) empty) (line ls r)) goal := by
  rw [← Child.row_test,line_value,push_eval]
  erw [project_witness,← push_eval]
  have k := forward r (lower ls v) h
  have c := (calibrate_one r.target _).mpr k
  rw [factor,calibrate_sub]
  erw [c.semantic dark]
  rfl

open HOM.TwoValued (QueryOK)

theorem checked_left (ls : List L) (q : HOM.Query L) (k : QueryOK q) :
    HOM.TwoValued.check (HOM.Surface.left (q.row ls)) = true := by
  have go {g : List GT} (xs : List L) (u : GTm g (TypedSpines.arrows (HOM.tail xs)))
      (h : HOM.TwoValued.check u = true) :
      HOM.TwoValued.check (HOM.Surface.feed u (q.tailInputs xs)) = true := by
    induction xs with
    | nil => exact check_app h ((HOM.TwoValued.check_ren ..).trans k.2.2)
    | cons i xs ih => exact ih _ (check_app h ((HOM.TwoValued.check_ren ..).trans (k.2.1 i)))
  exact go ls _ (check_app rfl ((HOM.TwoValued.check_ren ..).trans k.1))


def constant : Nat → Nat := fun _ => 1

theorem projected (ls : List L) (w : Tm [] (T ls)) :
    Link (K := N) Eq (Y ls)
      (eval Scan.constants Scan.Empty (.app (projectFn ls) w) constant (0 : Nat))
      (ev (lower ls (recoverX ls w)) emptyEnv) := by
  erw [project_value]
  exact closed_literal (K := N) Eq Scan.constants Scan.Empty (project ls) (check_project ls)
    (0 : Nat) constant rfl rfl _ _ (readX ls w)

theorem row_literal (s : GTm [t] .o) (h : HOM.TwoValued.check s = true)
    (v : GTm [] t) (w : Tm [] (New t))
    (k : Link (K := N) Eq t (eval Scan.constants Scan.Empty w constant (0 : Nat)) (ev v emptyEnv)) :
    eval Scan.constants Scan.Empty (sub (push w empty) (row s)) constant (0 : Nat) =
    ev s (GroundConversion.ext (ev v emptyEnv) emptyEnv) := by
  rw [push_eval]
  let z : Assignment N [New t] := extend (eval Scan.constants Scan.Empty w) Scan.Empty
  let e : Assignment N [mono t,O,D,New t] :=
    extend (a := mono t) (eval Scan.constants Scan.Empty w constant (0 : Nat))
      (extend (D := N) (a := O) (0 : Nat) (extend (D := N) (a := D) constant z))
  apply literal (K := N) Eq Scan.constants s h (.vs .vz) (.vs (.vs .vz))
    (lift (g := []) (fun i => nomatch i)) e (GroundConversion.ext (ev v emptyEnv) emptyEnv) rfl rfl
  intro _ j
  cases j with
  | z => exact k
  | s j => cases j

theorem line_back (ls : List L) (w : Tm [] (T ls)) (q : HOM.Query L)
    (k : QueryOK q) (tgt : q.target = true)
    (c : Conv (sub (push w empty) (line ls (q.row ls))) goal) :
    (q.row ls).Holds (lower ls (recoverX ls w)) := by
  have k' := row_literal _ (checked_left ls q k) _ _ (projected ls w)
  have a := congrFun (congrFun (c.semantic Scan.constants Scan.Empty) (0 : Nat)) charge
  rw [line_value,factor,calibrate,show (q.row ls).target = true from tgt,ite_eq_left rfl] at a
  apply (row_holds _ _).mpr
  rw [← k',show (q.row ls).target = true from tgt]
  exact a

def setOfRows (ls : List L) (rs : List (HOM.Row (HOM.parameters ls))) :=
  (extras ls).map (add ls) ++ rs.map (line ls)

theorem source_back (ls : List L) (ne : ls ≠ []) (as : List (HOM.Atom L)) (w : Tm [] (T ls))
    (h : ∀ s ∈ setOfRows ls (HOM.system ls ne as).equations, Conv (sub (push w empty) s) goal) :
    (HOM.system ls ne as).Solvable := by
  have p : Pass ls (recoverX ls w) charge :=
    fun s e => extra_back ls w s e (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨s,e,rfl⟩)))
  refine ⟨lower ls (recoverX ls w),?_⟩
  intro r hr
  have l := h _ (List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp hq with k|k
  · rcases original ls _ p q k with ⟨a,b⟩|a
    · exact line_back ls w q a b l
    · exact a
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp k
    apply line_back ls w _ a.admissible.2 _ l
    cases a <;> rfl

end Matching.Fixed.Functional.Branch
