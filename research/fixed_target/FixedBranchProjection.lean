import FixedBranchMatch

/-! # Printing the projection with changing binder depth

The ground placeholder is a de Bruijn variable. Every recursive step
in the allocator list adds two binders. A right fold over the positions
prints both the type of the remaining arguments and the program. -/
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

def varBits (i : Nat) := emit (termShape (.var i))

theorem count_labels : Effective inputCode Data.nat (fun i => (alphabet i).length) := by
  apply eff_congr (eff_length eff_marks)
  intro i
  rw [← Alphabet.marks_eq,List.length_map]

theorem eff_sum {m n : V → Nat} (h : Effective s Data.nat m) (k : Effective s Data.nat n) :
    Effective s Data.nat (fun i => m i + n i) := by
  apply eff_congr (eff_length (eff_append (eff_range h) (eff_range k)))
  intro i; simp

theorem eff_var {n : V → Nat} (h : Effective s Data.nat n) :
    Effective s bitsCode (fun i => varBits (n i)) := by
  have ones := eff_map (op := fun _ _ => true) unitCode unitCode Data.bit
    (eff_const _ _ true) (eff_unary (eff_succ h)) (eff_const _ _ ())
  have num := eff_append ones (eff_const _ _ [false])
  apply eff_congr (eff_node (eff_const s bitsCode (emit (.leaf 0))) num)
  intro i
  unfold varBits
  rw [termShape,emit_node]
  simp [emit,HOM.BinarySyntax.stream,BinaryCards.bits]

theorem eff_tree (v : HOM.Surface.Tree) {n : V → Nat} (h : Effective s Data.nat n) :
    Effective s bitsCode (fun i => bound (n i) v) := by
  induction v generalizing n with
  | var _ => exact eff_const _ _ _
  | a => exact eff_var h
  | c => exact eff_var (eff_succ h)
  | app _ _ l r => exact eff_app (l h) (r h)
  | lam _ _ ih => exact eff_bind (eff_const _ _ _) (ih (eff_succ h))

def closed (k : Nat) (v : GTm g t) := bound k (erase v)

theorem closed_app {u : GT} (k : Nat) (a : GTm g (.arr t u)) (b : GTm g t) :
    closed k (.app a b) = application (closed k a) (closed k b) := rfl

theorem closed_lam {u : GT} (k : Nat) (b : GTm (t :: g) u) :
    closed k (.lam b) = bindBits (emit (typeShape t)) (closed (k+1) b) := rfl

abbrev Pair := Bits × Bits
def prCode := pairCode bitsCode bitsCode

def base : Pair := (emit (typeShape (.arr HOM.Unary.F .o)),
  closed 0 (projectRest (g := []) ([] : List Unit)))

def extendRest (k j : Nat) (p : Pair) : Pair :=
  let domain := node (emit (typeShape HOM.Unary.E)) p.1
  let u := application (varBits 1)
    (application (closed (k+j+j+2) (action (g := []))) (varBits 0))
  (domain, bindBits domain (bindBits (emit (typeShape HOM.A)) (application p.2 u)))

theorem print_rest (ls : List L) (k j : Nat) :
    (List.range' j ls.length).foldr (extendRest k) base =
    (emit (typeShape (arrows (rest ls))),closed (k+j+j) (projectRest (g := g) ls)) := by
  induction ls generalizing j g with
  | nil => rfl
  | cons l ls ih =>
    rw [List.length_cons,List.range'_succ,List.foldr_cons,
      ih (g := HOM.A :: arrows (rest (l :: ls)) :: g)]
    unfold extendRest
    rw [show k+(j+1)+(j+1) = k+j+j+2 by omega]
    rfl

theorem eff_rest (k : Nat) :
    Effective inputCode prCode
      (fun p => (List.range (alphabet p).length).foldr (extendRest k) base) := by
  have args := eff_snd unitCode (pairCode prCode Data.nat)
  have pair := eff_first args
  have position := eff_second args
  have level := eff_succ (eff_succ (eff_sum (eff_sum (eff_const _ _ k) position) position))
  have domain := eff_node (eff_const _ _ (emit (typeShape HOM.Unary.E))) (eff_first pair)
  have u := eff_app (eff_const _ _ (varBits 1)) (eff_app
    (eff_tree (erase (action (g := []))) level) (eff_const _ _ (varBits 0)))
  exact eff_foldr (op := fun _ => extendRest k) unitCode Data.nat prCode
    (eff_prod domain (eff_bind domain (eff_bind (eff_const _ _ _) (eff_app (eff_second pair) u))))
    (eff_range count_labels) (eff_const _ _ _) (eff_const _ _ ())


theorem typed_rest (k : Nat) :
    Effective inputCode prCode (fun p =>
      (emit (typeShape (arrows (rest (alphabet p)))),
       closed k (projectRest (g := g) (alphabet p)))) := by
  apply eff_congr (eff_rest k)
  intro p
  rw [List.range_eq_range']
  exact print_rest (g := g) (alphabet p) k 0

theorem x_type : Effective inputCode bitsCode
    (fun p => emit (typeShape (X (alphabet p)))) := by
  have tail := eff_first (typed_rest (g := []) 0)
  apply eff_congr (eff_node (eff_const _ _ (emit (typeShape HOM.Unary.B))) tail)
  intro p
  exact (emit_node ..).symm

theorem x_term (k : Nat) :
    Effective inputCode bitsCode (fun p => closed k (project (g := g) (alphabet p))) := by
  have tail := eff_second (typed_rest (g := []) (k+2))
  apply eff_congr (eff_bind x_type (eff_bind (eff_const _ _ (emit (typeShape HOM.D)))
    (eff_app tail (eff_const _ _ (application (varBits 1)
      (application (closed (k+2) (enc (g := []))) (varBits 0)))))))
  intro p
  dsimp only
  have same {L : Type} (ls : List L) {d : List GT} : closed (k+2) (projectRest (g := []) ls) =
      closed (k+2) (projectRest (g := d) ls) := by
    exact congrArg Prod.snd ((print_rest (g := []) ls (k+2) 0).symm.trans
      (print_rest (g := d) ls (k+2) 0))
  rw [same (alphabet p) (d := HOM.D :: X (alphabet p) :: g)]
  rfl

theorem print_witness (v : GTm [] t) :
    emit (term (witness v)) =
      bindBits (emit (ty D)) (bindBits (emit (ty O)) (closed 0 v)) := by
  rw [witness,put_lam,put_lam]
  exact congrArg _ (congrArg _ (Print.put_abstract v .vz (.vs .vz) (fun i => nomatch i)
    rfl (fun i => nomatch i)))

theorem eff_witness {a : Input → GT} {v : ∀ i : Input, GTm [] (a i)}
    (h : Effective inputCode bitsCode (fun p => closed 0 (v p))) :
    Effective inputCode bitsCode (fun p => emit (term (witness (v p)))) := by
  apply eff_congr (eff_bind (eff_const _ _ (emit (ty D))) (eff_bind (eff_const _ _ (emit (ty O))) h))
  intro p
  exact (print_witness _).symm

theorem new_code (t : GT) : emit (ty (New t)) =
    node (emit (ty D)) (node (emit (ty O)) (emit (typeShape t))) := by
  change emit (.node (ty D) (.node (ty O) (ty (mono t)))) = _
  rw [emit_node,emit_node,Scan.mono_code]

theorem eff_new {a : Input → GT}
    (h : Effective inputCode bitsCode (fun p => emit (typeShape (a p)))) :
    Effective inputCode bitsCode (fun p => emit (ty (New (a p)))) := by
  apply eff_congr (eff_node (eff_const _ _ (emit (ty D))) (eff_node (eff_const _ _ (emit (ty O))) h))
  intro p
  exact (new_code _).symm

theorem input_type : Effective inputCode bitsCode (fun p => emit (ty (B p))) :=
  eff_new x_type

theorem y_type : Effective inputCode bitsCode (fun p => emit (ty (New (Y (alphabet p))))) := by
  apply eff_new
  apply eff_congr (Printing.eff_type eff_marks)
  intro p
  rw [← Printing.type_eq]
  suffices ∀ (xs : List (HOM.PCP.Label p)), HOM.tail (xs.map Alphabet.view) = HOM.tail xs by
    rw [← Alphabet.marks_eq]
    unfold Y HOM.unknown HOM.parameters
    rw [this]
  intro xs
  simp only [HOM.tail_types,List.length_map]

end Matching.Fixed.Functional.Branch
