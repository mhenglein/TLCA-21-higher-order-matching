import FixedWord

/-! # Classification of pure fixed targets through order three

The body of the long normal form is a first-order tree. A single
leaf is decidable by cellularization. Any application gives a test
for Church one. The hardness source is Tsukada's PCP reduction. -/
namespace Matching.Fixed.Functional

open Adversary
open Adversary.Trim (C one)
open Scan (One ty term)
open HOM.PCP (Input Solution)
open HOM.Computability (Effective eff_const eff_congr)
open HOM.Computability.Printing (bitsCode emit emit_node eff_node eff_app)
open HOM.Computability.Alphabet (inputCode)
open MachineDiagonal (Program)
variable {S T : Ty} {u : Tm [] S}

/-- The order is that of the single unknown. Its type may vary. -/
def Restricted (u : Tm [] S) (d : Nat) (P : Problem) :=
  (∃ t, P.unknowns = [t] ∧ One t ∧ t.order = d) ∧ P.result = S ∧ HEq P.rhs u ∧
  Uses [] P.lhs ∧ Uses [] P.rhs

def Single (u : Tm [] S) (P : Problem) :=
  Restricted u 7 P ∧ Marker.calls (code P.lhs) = 1 ∧ Marker.calls (nf P.lhs) = 1

/-- An effective reduction to the printed matching problems. The
converse allows arbitrary substitutions. The forward witnesses are pure. -/
def Hard (K : Problem → Prop) :=
  ∃ F : Input → Problem, Effective inputCode bitsCode (fun p => Scan.bits (F p)) ∧
    ∀ p, K (F p) ∧ (Solution p ↔ Solvable (F p)) ∧ (Solution p → PureSolution (F p))

variable {K : Problem → Prop}

theorem Hard.machine (h : Hard K) (d : Program) : ¬ ∀ P, K P → Scan.Answers d P := by
  obtain ⟨_,b,v⟩ := h
  exact fun k => no_machine b (fun p => (v p).2.1) d (fun p => k _ (v p).1)

theorem Hard.pure (h : Hard K) (d : Program) :
    ¬ ∀ P, K P → DecidesAt d (Scan.bits P) (PureSolution P) := by
  obtain ⟨F,b,v⟩ := h
  have q (p : Input) : Solution p ↔ PureSolution (F p) :=
    ⟨(v p).2.2,fun ⟨σ,e,_⟩ => (v p).2.1.mpr ⟨σ,e⟩⟩
  exact fun k => no_machine b q d (fun p => k _ (v p).1)

theorem Hard.negative (h : Hard K) (c : Algorithm) :
    ¬ ∀ P, K P → ((∃ y, HOM.Computability.Eval c (bitsCode (Scan.bits P)) y) ↔ ¬ Solvable P) := by
  obtain ⟨_,b,v⟩ := h
  exact fun k => no_reject b (fun p => (v p).2.1) c (fun p => k _ (v p).1)

theorem Hard.language (h : Hard K) (d : Program) :
    ¬ HOM.BinarySyntax.DecidesLanguage d (Language K) :=
  language_undecidable K d (h.machine d)

def Site.problem (a : Site u) (t : Tm [T] C) : Problem :=
  ⟨[T],S,.app (sub empty a.hole) t,u⟩

theorem Site.solves (a : Site u) (t : Tm [T] C) (σ : Sub [T] []) :
    Solves (a.problem t) σ ↔ Conv (sub σ t) one := by
  change Conv (sub σ (.app (sub empty a.hole) t)) u ↔ _
  rw [sub,weaken_close]
  exact a.exactTest _

theorem Site.pure_solution (a : Site u) (t : Tm [T] C) (h : PureSolution ⟨[T],C,t,one⟩) :
    PureSolution (a.problem t) := by
  obtain ⟨σ,b,c⟩ := h
  exact ⟨σ,(a.solves _ _).mpr b,c⟩

theorem Site.print (a : Site u) {B : Input → Ty} (t : ∀ p : Input, Tm [B p] C)
    (b : Effective inputCode bitsCode (fun p => emit (ty (B p))))
    (l : Effective inputCode bitsCode (fun p => emit (term (t p)))) :
    Effective inputCode bitsCode (fun p => Scan.bits (a.problem (t p))) := by
  have ctx := eff_node b (eff_const _ _ (emit (.leaf 0)))
  have v := eff_app (eff_const _ _ (emit (term a.hole))) l
  have body := eff_node v (eff_const _ _ (emit (term u)))
  apply eff_congr (eff_node ctx (eff_node (eff_const _ _ (emit (ty S))) body))
  intro p
  simp only [Scan.bits,Scan.shape,problem,Scan.context,emit_node,Print.put_app,Scan.shift_code]


theorem fifth (a : Site u) (m : Uses [] u) : Hard (Restricted u 5) := by
  refine ⟨fun p => a.problem (Q p),a.print Q Print.unknown Print.print_product,?_⟩
  intro p
  refine ⟨⟨⟨_,rfl,new_ok _,new_order _⟩,rfl,HEq.rfl,⟨uses_weaken a.pure,product_pure _ _⟩,m⟩,
    (Once.product_one p).trans (exists_congr (fun σ => (a.solves (Q p) σ).symm)),?_⟩
  intro h
  obtain ⟨σ,b,c⟩ := (pure_reduction p).mp h
  exact ⟨σ,(a.solves _ σ).mpr ((is_one p σ).mp b),c⟩

theorem seventh (a : Site u) (m : Uses [] u) : Hard (Single u) := by
  let t (p : Input) : Tm [Judge (U p)] C := Numeral.outer (Avoid.argument (Q p))
  refine ⟨fun p => a.problem (t p),a.print t judge_bits Once.left_bits,?_⟩
  intro p
  have l := (Once.restricted p).2.2.1
  have e : One (Judge (U p)) := ⟨⟨new_ok _,atom_ok⟩,atom_ok⟩
  refine ⟨⟨⟨⟨_,rfl,e,judge_order (new_order _)⟩,rfl,HEq.rfl,⟨uses_weaken a.pure,l⟩,m⟩,
      a.count (Avoid.argument (Q p))⟩,?_,fun h => a.pure_solution (t p) ((Once.pure p).mp h)⟩
  exact (Once.reduction p).trans (exists_congr (fun σ => (a.solves (t p) σ).symm))

/-- The easy side places no restriction on the left or the unknowns. -/
def Easy (u : Tm [] S) := ∀ (Γ : Ctx) (l : Tm Γ S),
  Cellular.solve ⟨Γ,S,l,u⟩ = true ↔ Solvable ⟨Γ,S,l,u⟩

theorem easy (h : Cellular.terminal (nf u) = true) : Easy u :=
  fun _ _ => Cellular.leaf_decision h

theorem hard (p : Uses [] u) (r : S.order ≤ 3) (h : Cellular.terminal (nf u) = false) :
    Hard (Restricted u 5) ∧ Hard (Single u) := by
  obtain ⟨a⟩ := locate u p r h
  exact ⟨fifth a p,seventh a p⟩

/-- The target is inspected after beta normalization and long eta expansion.
This is matching against one fixed right side, not contextual equivalence. -/
theorem classify (u : Tm [] S) (p : Uses [] u) (r : S.order ≤ 3) :
    (Cellular.terminal (nf u) = true ∧ Easy u) ∨
    (Cellular.terminal (nf u) = false ∧ Hard (Restricted u 5) ∧ Hard (Single u)) := by
  cases h : Cellular.terminal (nf u) with
  | true => exact .inl ⟨rfl,easy h⟩
  | false => exact .inr ⟨rfl,hard p r h⟩


/- Boundary instances. A beta redex can erase the only application,
and eta expansion can reveal one that is absent in the input. -/
open Scan (O D)
open Adversary.Powers (numeral)

theorem zero : Easy (numeral 0) := easy rfl

theorem positive (n : Nat) :
    Hard (Restricted (numeral (n+1)) 5) ∧ Hard (Single (numeral (n+1))) := by
  have v (k : Nat) : Uses [] (numeral (Γ := []) k) := by
    induction k with
    | zero => exact ⟨unary_ok,atom_ok,atom_ok⟩
    | succ _ ih => exact ⟨unary_ok,atom_ok,unary_ok,ih.2.2⟩
  exact hard (v (n+1)) (by decide) rfl

theorem eta : Hard (Restricted identity 5) ∧ Hard (Single identity) :=
  hard ⟨unary_ok,unary_ok⟩ (by decide) rfl

def erased : Tm [] C :=
  .lam (.lam (.app (.lam (.var (.vs .vz))) (.app (.var (.vs .vz)) (.var .vz))))

theorem erased_easy : Easy erased := easy rfl

abbrev TwoLetters := D ⇒ D ⇒ O ⇒ O

def spell : List Bool → Tm [O,D,D] O
  | [] => .var .vz
  | false :: w => .app (.var (.vs .vz)) (spell w)
  | true :: w => .app (.var (.vs (.vs .vz))) (spell w)

def word (w : List Bool) : Tm [] TwoLetters := .lam (.lam (.lam (spell w)))

theorem empty_word : Easy (word []) := easy rfl

theorem nonempty_word (b : Bool) (w : List Bool) :
    Hard (Restricted (word (b :: w)) 5) ∧ Hard (Single (word (b :: w))) := by
  have v (s : List Bool) : Uses [] (spell s) := by
    induction s with
    | nil => exact atom_ok
    | cons j _ ih => cases j <;> exact ⟨unary_ok,ih⟩
  exact hard ⟨unary_ok,unary_ok,atom_ok,v _⟩ (by decide) (by cases b <;> rfl)

end Matching.Fixed.Functional
