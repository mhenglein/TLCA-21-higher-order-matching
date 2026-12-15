import ExactOrder

/-! An order bound on the unnormalized C208 printer, including all
redexes in Takeshi Tsukada's rows and in the local product and wrapper. -/
namespace Matching.OnceSix.Boundary
open OnceFive.Tests (top)
open Scan (GT GTm mono O D)
open TypedSpines (arrows)
open HOM (Query Atom Inputs)
open HOM.PCP (Input reduce)
open Fixed (New Q U)
open Adversary
open MachineDiagonal (Program)
variable {L : Type} {g h ts : List GT} {a : GT} {Γ Δ : Ctx} {b : Ty}

def sourceMax : {g : List GT} → {a : GT} → GTm g a → Nat
  | _, a, .var _ => (mono a).order
  | _, _, .a => 1
  | _, _, .c => 2
  | _, .arr a b, .lam t => max (mono (.arr a b)).order (sourceMax t)
  | _, a, .app f s => max (mono a).order (max (sourceMax f) (sourceMax s))

theorem source_ren (t : GTm g a) (ρ : GroundConversion.Ren g h) :
    sourceMax (GroundConversion.ren t ρ) = sourceMax t := by
  induction t generalizing h with
  | var | a | c => rfl
  | app _ _ l r => rw [GroundConversion.ren,sourceMax,l,r,sourceMax]
  | lam _ ih => rw [GroundConversion.ren,sourceMax,ih,sourceMax]

theorem source_transfer (t : GTm g a) (x : Var Γ O) (f : Var Γ D) (ρ : Fixed.Vars g Γ) :
    top (Fixed.abstractAt t x f ρ) = sourceMax t := by
  induction t generalizing Γ with
  | var | a | c => rfl
  | @app g a b t v l r =>
    exact congrArg (max (mono b).order) (congr (congrArg max (l x f ρ)) (r x f ρ))
  | @lam a g b t ih =>
    exact congrArg (max (mono (.arr a b)).order) (ih (.vs x) (.vs f) (Fixed.lift ρ))

/-- Exact maxima in each of the three kinds of supplied term, uniformly
in the label type and in the length of the alphabet. -/
def Fits (q : Query L) :=
  sourceMax q.root = 2 ∧ (∀ i, sourceMax (q.alloc i) = 4) ∧ sourceMax q.reader = 3

theorem base_fits (q : Query L) (e : q ∈ HOM.Base.rows L) : Fits q := by
  simp only [HOM.Base.rows,HOM.channels,HOM.branches,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at e
  repeat' first | subst q; exact ⟨rfl,fun _ => rfl,rfl⟩ | rcases e with e | e

theorem atom_fits (a : Atom L) : Fits a.compile := by
  cases a with
  | first g =>
    refine ⟨rfl,?_,rfl⟩
    intro i
    cases h : g i <;> simp only [Atom.compile,Atom.firstRow,h] <;> rfl
  | ord g =>
    refine ⟨rfl,?_,rfl⟩
    intro i
    cases h : g i <;> simp only [Atom.compile,Atom.ordRow,h] <;> rfl
  | next src dst ending =>
    refine ⟨rfl,?_,?_⟩
    · intro i
      cases g : dst i <;> cases h : src i <;>
        simp only [Atom.compile,Atom.nextRow,g,h] <;> rfl
    · cases ending <;> rfl
  | gapEx s t c | gapEmpty s t c =>
    refine ⟨rfl,?_,rfl⟩
    intro i
    cases g : s i <;> cases h : t i <;> cases j : c i <;>
      simp only [Atom.compile,Atom.gapRow,g,h,j] <;> rfl

def InputsFit : {ts : List GT} → Inputs ts → Prop
  | _, .nil => True
  | _, .cons x xs => sourceMax x ≤ 4 ∧ InputsFit xs

theorem row_fits (q : Query L) (u : Fits q) (ls : List L) : InputsFit (q.row ls).args := by
  refine ⟨Nat.le_trans (Nat.le_of_eq u.1) (by decide),?_⟩
  change InputsFit (q.tailInputs ls)
  induction ls with
  | nil => exact ⟨Nat.le_trans (Nat.le_of_eq u.2.2) (by decide),trivial⟩
  | cons i _ ih => exact ⟨Nat.le_of_eq (u.2.1 i),ih⟩

theorem feed_fits (xs : Inputs ts) (f : GTm g (arrows ts)) (e : InputsFit xs)
    (k : (mono (arrows ts)).order ≤ 5) (l : sourceMax f ≤ 5) :
    sourceMax (HOM.Surface.feed f xs) ≤ 5 := by
  induction xs with
  | nil => exact l
  | @cons a ts t xs ih =>
    change max ((mono a).order + 1) (mono (arrows ts)).order ≤ 5 at k
    have z := (Nat.max_le.mp k).2
    apply ih _ e.2 z
    change max (mono (arrows ts)).order (max (sourceMax f)
      (sourceMax (GroundConversion.ren (d := g) t (fun i => nomatch i)))) ≤ 5
    rw [source_ren]
    exact Nat.max_le.mpr ⟨z,Nat.max_le.mpr ⟨l,Nat.le_trans e.1 (by decide)⟩⟩

theorem generated_fits (p : Input) (r : HOM.Row (reduce p).parameters)
    (h : r ∈ (reduce p).equations) : sourceMax (HOM.Surface.left r) ≤ 5 := by
  have k := (Scan.degree (arrows (reduce p).parameters)).trans (reduce p).fifth
  apply feed_fits (g := [arrows (reduce p).parameters]) r.args (.var .z)
    _ (Nat.le_of_eq k) (Nat.le_of_eq k)
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp h
  apply row_fits
  rcases List.mem_append.mp m with e|e
  · exact base_fits _ e
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
    exact atom_fits _

theorem row_le (t : GTm [a] .o) (h : (mono a).order = 5) (l : sourceMax t ≤ 5) :
    top (Fixed.row t) ≤ 6 := by
  have u : top (Fixed.body t) = sourceMax t :=
    source_transfer (Γ := [mono a,O,D,New a]) t (.vs .vz) (.vs (.vs .vz))
      (Fixed.lift (g := []) (fun i => nomatch i))
  change max 3 (max 2 (max 1 (max (max (max ((mono a).order + 1) 1) (top (Fixed.body t)))
    (max (mono a).order (max (max (max 2 (mono a).order) (max (max 3 (max 2 (mono a).order)) 2)) 1))))) ≤ 6
  omega

theorem factor_le (p : Input) (r : HOM.Row (reduce p).parameters)
    (h : r ∈ (reduce p).equations) : top (Fixed.factor r) ≤ 6 := by
  have o := (Scan.degree (arrows (reduce p).parameters)).trans (reduce p).fifth
  have s := row_le _ o (generated_fits _ r h)
  unfold Fixed.factor Fixed.calibrate
  split
  · exact s
  · change max 3 (max 4 (top (Fixed.row (HOM.Surface.left r)))) ≤ 6
    omega

theorem product_le (p : Input) : top (Q p) ≤ 6 := by
  suffices h : ∀ rs : List (HOM.Row (reduce p).parameters), rs ⊆ (reduce p).equations →
      top (Fixed.product rs) ≤ 6 from h _ (fun _ x => x)
  intro rs
  induction rs with
  | nil => exact fun _ => show 3 ≤ 6 by decide
  | cons r rs ih =>
    intro m
    have a := factor_le p r (m List.mem_cons_self)
    have u := ih (fun _ z => m (List.mem_cons_of_mem _ z))
    change max 3 (max (max 4 (max 4 (top (Fixed.factor r)))) (top (Fixed.product rs))) ≤ 6
    omega

theorem top_ren (t : Tm Γ b) (ρ : Ren Γ Δ) : top (ren ρ t) = top t := by
  induction t generalizing Δ with
  | var | con => rfl
  | app _ _ l r => rw [ren,top,l,r,top]
  | lam _ ih => rw [ren,top,ih,top]

theorem wrapper (t : Tm [b] Adversary.Trim.C) (h : b.order = 5) (l : top t ≤ 6) :
    top (Numeral.outer (Avoid.argument t)) = 7 := by
  simp only [Numeral.outer,top,top_ren,Avoid.argument]
  have c : top (Avoid.check (Γ := [b,O,D])) = 4 := rfl
  have j := Fixed.judge_order h
  change max 3 (max 2 (max 1 (max (Fixed.Judge b).order
    (max (Fixed.Ask b).order
      (max 1 (max (max 2 (max (max 3 (max (top (Avoid.check (Γ := [b,O,D]))) (top t))) 2)) 1)))))) = 7
  have f : (Fixed.Ask b).order = 6 := by change max (b.order + 1) 1 = 6; omega
  omega

/-- Both orders apply to the original bit printer. No postprocessing. -/
def Limited (n : Nat) (P : Problem) :=
  Exact n P ∧ top P.lhs = n ∧ top P.rhs = 3

theorem printed (p : Input) : Limited 7 (Fixed.Once.task p) :=
  ⟨old_exact (Fixed.Once.restricted p),wrapper (Q p) (Fixed.new_order _) (product_le p),rfl⟩

theorem printed_threshold :
    (∀ n ≤ 6, ∀ P, Limited n P → (Rigid.solve P = true ↔ Solvable P)) ∧
    (∀ d : Program, ¬ ∀ P, Limited 7 P → Scan.Answers d P) :=
  ⟨fun _ o _ h => decision o h.1,fun d h =>
    Fixed.no_machine Fixed.Once.bits Fixed.Once.reduction d (fun p => h _ (printed p))⟩

end Matching.OnceSix.Boundary
