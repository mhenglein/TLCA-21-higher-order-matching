import AdvParallel

/-! A different failure convention goes too far in the other direction.
A dark second argument cannot be ignored selectively under the hidden bit.
The conclusion is exact βη independence at the numeral result type. -/
namespace Matching.Adversary.Silent

open Trim
open Hidden (B bit)
open Cellular (Bits V Le Real zero nil off)

variable {a : Ty} {Γ : Ctx}

def link : (a : Ty) → V a → Obj a → Obj a → Prop
  | .atom _, p, q, r => p = true → q = r
  | .arr a b, p, q, r => ∀ x y z, link a x y z → link b (p x) (q y) (r z)

theorem silent (a : Ty) (x y : Obj a) : link a (zero a) x y := by
  induction a with
  | atom => exact fun h => False.elim (Bool.false_ne_true h)
  | arr _ _ _ ih => exact fun _ _ _ _ => ih _ _

theorem fundamental (t : Tm Γ a) (e : Assignment Bits Γ) (f g : Assignment Tree Γ)
    (p : ∀ {b} (x : Var Γ b), link b (e x) (f x) (g x)) :
    link a (eval off e t) (eval rigid f t) (eval rigid g t) := by
  induction t with
  | var x => exact p x
  | con => exact silent _ _ _
  | app _ _ ih k => exact ih e f g p _ _ _ (k e f g p)
  | lam _ ih =>
    intro x y z r
    apply ih (extend x e) (extend y f) (extend z g)
    intro _ j
    cases j with
    | vz => exact r
    | vs j => exact p j

abbrev read (t : Tm [] a) := Cellular.run t nil
abbrev tree (t : Tm [] a) := eval rigid reflectVars t

theorem closed (t : Tm [] a) : link a (read t) (tree t) (tree t) :=
  fundamental _ _ _ _ (fun x => nomatch x)

theorem inputs (d e : Bool) : Le 0 B (read (bit d)) (read (bit e)) := by
  have p := Hidden.bit_tracks d e 0 (fun _ _ => false) nil nil (fun x => nomatch x)
  have eq : Cellular.paint (fun _ _ => false) = off := by
    funext a j
    cases a <;> rfl
  unfold Cellular.value at p
  rw [eq] at p
  exact p

def invoke (t : Tm [] (B ⇒ a ⇒ C)) (d : Bool) (s : Tm [] a) : Tm [] C :=
  .app (.app t (bit d)) s

theorem survives (t : Tm [] (B ⇒ a ⇒ C)) (d e : Bool) (s : Tm [] a)
    (p : read (invoke t d s) id true = true) :
    read (invoke t e s) id true = true := by
  let elt {b : Ty} (v : Tm [] b) := Cellular.evalD v nil
  let x : Cellular.D o := ⟨true,Real.bit _ _⟩
  let f := elt (.lam (.var .vz) : Tm [] U)
  exact (elt t).property.self 0 (elt (bit d)) (elt (bit e)) (inputs d e)
    (elt s) (elt s) ((elt s).property.self _) f f (f.property.self _)
    x x (x.property.self _) rfl p

/-- The second argument can have arbitrary type, and the two replacements
are arbitrary closed terms. The first argument may change at the same time. -/
theorem independent (t : Tm [] (B ⇒ a ⇒ C)) (d e : Bool) (s y z : Tm [] a)
    (k : read s = zero a) (p : read (invoke t d s) id true = true) :
    Conv (invoke t e y) (invoke t e z) := by
  have h := survives t d e s p
  have m : link a (read s) (tree y) (tree z) := by rw [k]; exact silent _ _ _
  have r := closed t _ _ _ (closed (bit e)) _ _ _ m
  apply conv_iff.mpr
  unfold nf
  have eq : tree (invoke t e y) = tree (invoke t e z) := by
    funext f x
    exact r id f f (fun p q u g b => congrArg f (g b)) true x x (fun _ => rfl) h
  rw [show eval rigid reflectVars (invoke t e y) = eval rigid reflectVars (invoke t e z) from eq]

/-- A stuck constant fully applied to any arguments is dark on bits. -/
def abort : Tm [] B := .lam (.lam (.lam (.lam (.con 0))))

theorem fail_and (t : Tm [] (B ⇒ B ⇒ B)) (s : Tm [] B) (k : read s = zero B) :
    ¬ (Parallel.responds t (bit false) s false ∧
      Parallel.responds t (bit true) (bit false) false ∧
      Parallel.responds t (bit true) (bit true) true) := by
  rintro ⟨p,q,r⟩
  let v : Tm [] (B ⇒ B ⇒ C) := .lam (.lam
    (.app (.app (.app (.app (sub empty t) (.var (.vs .vz))) (.var .vz)) two) one))
  have scale_test (d b : Bool) (u : Tm [] B) (w : Parallel.responds t (bit d) u b) :
      Conv (invoke v d u) (scale b) := by
    have h := Conv.app (Conv.app w (Conv.refl two)) (Conv.refl one)
    have eq : Conv (invoke v d u) (.app (.app (.app (.app t (bit d)) u) two) one) := by
      apply by_eval
      intro e
      have z : ∀ e' : Assignment Tree [B,B], eval rigid e' (sub empty t) = eval rigid e t := by
        intro e'
        rw [eval_sub]
        congr 1
        funext _ i
        cases i
      simp only [invoke,v,eval,z]
      rfl
    apply eq.trans
    apply h.trans
    cases b <;> exact Hidden.pick _ true false
  have h := scale_test false false s p
  have a : read (invoke v false s) id true = true := by
    unfold read Cellular.run
    rw [h.semantic off]
    rfl
  have e := independent v false true s (bit false) (bit true) k a
  have bad := ((scale_test true false _ q).symm.trans (e.trans (scale_test true true _ r))).same_nf
  cases bad

theorem constant_failure (t : Tm [] (B ⇒ B ⇒ B)) :
    ¬ (Parallel.responds t (bit false) abort false ∧
      Parallel.responds t (bit true) (bit false) false ∧
      Parallel.responds t (bit true) (bit true) true) := fail_and t abort rfl

end Matching.Adversary.Silent
