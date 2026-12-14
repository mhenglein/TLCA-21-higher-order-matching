import AdvSyntaxWalk

/-! Package any finite set of tests without adding rigid constants.
Rigid symbols occur only in the proof of injectivity, as arguments
to the Church list. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

abbrev Bundle (a : Ty) := (a ⇒ Ans ⇒ Ans) ⇒ Ans ⇒ Ans

def consOp : Tm Γ (a ⇒ Bundle a ⇒ Bundle a) :=
  .lam (.lam (.lam (.lam
    (.app (.app (.var (.vs .vz)) (.var (.vs (.vs (.vs .vz)))))
      (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz))))))

def cellTm (x : Tm Γ a) (y : Tm Γ (Bundle a)) : Tm Γ (Bundle a) :=
  .app (.app consOp x) y

def bundle (f : X → Tm Γ a) : List X → Tm Γ (Bundle a)
  | [] => .lam (.lam (.var .vz))
  | i :: l => cellTm (f i) (bundle f l)

def unpack (t : Tm Γ (Bundle a)) : Tm Γ Ans := .app (.app t (.con 1)) (.con 0)

theorem unpack_cell (x : Tm Γ a) (y : Tm Γ (Bundle a)) :
    Conv (unpack (cellTm x y)) (consTest x (unpack y)) := by
  apply by_eval
  intro _
  rfl

theorem unpack_tail {x x' : Tm Γ a} {y y' : Tm Γ (Bundle a)}
    (h : Conv (unpack (cellTm x y)) (unpack (cellTm x' y'))) :
    Conv x x' ∧ Conv (unpack y) (unpack y') :=
  cons_eq.mp ((unpack_cell x y).symm.trans (h.trans (unpack_cell x' y')))

theorem sub_bundle (f : X → Tm Γ a) (l : List X) (σ : Sub Γ Δ) :
    sub σ (bundle f l) = bundle (fun i => sub σ (f i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change cellTm (sub σ (f i)) (sub σ (bundle f l)) = _
    rw [ih]
    rfl

theorem components (f g : X → Tm Γ a) (l : List X)
    (h : Conv (unpack (bundle f l)) (unpack (bundle g l))) :
    ∀ i ∈ l, Conv (f i) (g i) := by
  induction l with
  | nil => exact fun _ k => nomatch k
  | cons i l ih =>
    obtain ⟨p,q⟩ := unpack_tail (x := f i) (x' := g i) (y := bundle f l) (y' := bundle g l) h
    exact List.forall_mem_cons.mpr ⟨p,ih q⟩

theorem bundle_iff (f g : X → Tm Γ a) (l : List X) :
    Conv (bundle f l) (bundle g l) ↔ ∀ i ∈ l, Conv (f i) (g i) := by
  constructor
  · intro h
    exact components _ _ _ (.app (.app h (.refl _)) (.refl _))
  · intro h
    induction l with
    | nil => exact .refl _
    | cons i l ih =>
      obtain ⟨p,q⟩ := List.forall_mem_cons.mp h
      exact .app (.app (.refl consOp) p) (ih q)

end Matching.Adversary.Arena.Code
