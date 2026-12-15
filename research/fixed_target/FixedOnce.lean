import FixedSeventhBits
import AdvAvoid

/-! # One equation with one head occurrence and a fixed numeral

The source here is Tsukada's PCP reduction via the local product Q.
Avoid.one_number is the separate, target-preserving queue lemma. -/
namespace Matching.Fixed.Once

open Scan (O D One ty term)
open Adversary
open Adversary.Trim (C one)
open Adversary.Powers (numeral)
open HOM.PCP (Input Solution)
open HOM.Computability (Effective eff_const eff_congr)
open HOM.Computability.Printing (bitsCode emit emit_node eff_node eff_app)
open HOM.Computability.Alphabet (inputCode)
open MachineDiagonal (Program)
variable {Γ : Ctx} {S : Ty}

def task (p : Input) := Avoid.instanceAt 1 (Q p)

/-- The display is λ f x. Z k, with only f and x in scope in k.
Count the unknown literally both before and after normalization. -/
def AtOne (P : Problem) :=
  (∃ (s : Ty) (k : Tm [O,D] (Ask s)), One s ∧ s.order = 5 ∧
    P = ⟨[Judge s],C,Numeral.outer k,numeral 1⟩) ∧
  (∃ t, P.unknowns = [t] ∧ t.order = 7 ∧ One t) ∧
  Uses [] P.lhs ∧ Uses [] P.rhs ∧
  Marker.calls (code P.lhs) = 1 ∧ Marker.calls (nf P.lhs) = 1

theorem arg_uses (t : Tm [S] C) (s : One S) (e : Uses [] t) :
    Uses [] (Avoid.argument t) := by
  have c : Uses [] (Avoid.check (Γ := [S,O,D])) :=
    ⟨church_ok,unary_ok,atom_ok,⟨church_ok,atom_ok,atom_ok⟩,
      ⟨church_ok,unary_ok⟩,atom_ok⟩
  exact ⟨s,⟨⟨c,(uses_ren _ t _).mpr e⟩,unary_ok⟩,atom_ok⟩

theorem restricted (p : Input) : AtOne (task p) := by
  have u : One (U p) := new_ok _
  have a : One (Judge (U p)) := ⟨⟨u,atom_ok⟩,atom_ok⟩
  have k := arg_uses (Q p) u (product_pure _ _)
  exact ⟨⟨_,_,u,new_order _,rfl⟩,⟨_,rfl,judge_order (new_order _),a⟩,
    ⟨unary_ok,atom_ok,a,(uses_ren _ _ _).mpr k⟩,
    ⟨unary_ok,atom_ok,unary_ok,atom_ok⟩,Numeral.single _⟩

theorem product_one (p : Input) :
    Solution p ↔ Solvable ⟨[U p],C,Q p,numeral 1⟩ :=
  (Fixed.reduction p).trans (exists_congr (fun σ => is_one p σ))

theorem reduction (p : Input) : Solution p ↔ Solvable (task p) :=
  (product_one p).trans (Avoid.one_number (Q p) 1).symm

theorem pure (p : Input) : Solution p ↔ PureSolution (task p) := by
  constructor
  · intro a
    obtain ⟨σ,h,k⟩ := (pure_reduction p).mp a
    let t : Tm [] (U p) := σ .vz
    have v : Conv (Marker.plug t (Q p)) (numeral 1) := by
      erw [Marker.plug,one_sub (S := U p) σ]
      exact (is_one p σ).mp h
    refine ⟨_,Avoid.choose (Q p) v,?_⟩
    intro _ i
    cases i with
    | vz => exact pure_supply t (new_ok _) (k .vz)
    | vs i => cases i
  · rintro ⟨σ,h,_⟩
    exact (reduction p).mpr ⟨σ,h⟩

theorem open_reduction (p : Input) : Solution p ↔ OpenSolvable (task p) :=
  (reduction p).trans (open_iff _).symm


/-- The fresh binders go below the unknown. In Q its argument y is
still the closest binder, so its printed indices stay unchanged. -/
theorem left_bits :
    Effective inputCode bitsCode (fun p => emit (term (task p).lhs)) := by
  have v (i : Nat) := eff_const inputCode bitsCode (emit (HOM.BinarySyntax.termShape (.var i)))
  have q := eff_app (eff_const _ _ (emit (term (Avoid.check (Γ := []))))) Print.print_product
  have k := Print.eff_bind Print.unknown (eff_app (eff_app q (v 2)) (v 1))
  apply eff_congr (Print.eff_bind (eff_const _ _ (emit (ty D)))
    (Print.eff_bind (eff_const _ _ (emit (ty O))) (eff_app (v 2) k)))
  intro p
  change _ = emit (term (Numeral.outer (Avoid.argument (Q p))))
  have a : term (ren (rlift (rlift (shift (a := Judge (U p))))) (Avoid.argument (Q p))) =
      term (Avoid.argument (Q p)) := by
    apply Scan.ren_code
    intro b j
    cases j with
    | vz => rfl
    | vs i => cases i with
      | vz => rfl
      | vs i => cases i
  have b : term (ren (rlift (Numeral.keep (Γ := [O,D]))) (Q p)) = term (Q p) := by
    apply Scan.ren_code
    intro _ j
    cases j with
    | vz => rfl
    | vs i => cases i
  symm
  erw [Numeral.outer,Print.put_lam,Print.put_lam,Print.put_app,a]
  erw [Avoid.argument,Print.put_lam,Print.put_app,Print.put_app,Print.put_app,b]
  rfl

theorem bits : Effective inputCode bitsCode (fun p => Scan.bits (task p)) := by
  have ctx := eff_node judge_bits (eff_const _ _ (emit (.leaf 0)))
  have body := eff_node left_bits (eff_const _ _ (emit (term (numeral (Γ := []) 1))))
  apply eff_congr (eff_node ctx (eff_node (eff_const _ _ (emit (ty C))) body))
  intro p
  simp only [Scan.bits,Scan.shape,task,Avoid.instanceAt,Scan.context,emit_node]

theorem undecidable (d : Program) : ¬ ∀ P, AtOne P → Scan.Answers d P :=
  fun h => no_machine bits reduction d (fun p => h _ (restricted p))

theorem pure_undecidable (d : Program) :
    ¬ ∀ P, AtOne P → DecidesAt d (Scan.bits P) (PureSolution P) :=
  fun h => no_machine bits pure d (fun p => h _ (restricted p))

theorem negative (c : Algorithm) :
    ¬ ∀ P, AtOne P → ((∃ y, HOM.Computability.Eval c (bitsCode (Scan.bits P)) y) ↔ ¬ Solvable P) :=
  fun h => no_reject bits reduction c (fun p => h _ (restricted p))

end Matching.Fixed.Once
