import RigidCut

/-! One actual experiment has a bounded long witness. Its alphabet
includes all rigid input symbols as well as spares at atoms. -/
namespace Matching.OnceSix.Rigid
open Ground Interpolation
open OnceFive (open_feed block fee left)
open Visibility (heads)
variable {Γ Δ : Ctx} {a T : Ty} {P : Problem} {i H : Nat} {S : Sig}

def width (P : Problem) (H : Nat) := (H + H + 1) * block P
def Small (P : Problem) (H : Nat) (x : Tm [] T) :=
  Long x ∧ Uses P.alphabet x ∧ expense x ≤ width P H

theorem unpack (Γ : Ctx) (x : Tm [] (domains Γ a)) (l : Long x) (u : Uses S x) :
    ∃ t : Tm Γ a, Long t ∧ Uses S t ∧ close t = x := by
  induction Γ generalizing a with
  | nil => exact ⟨x,l,u,rfl⟩
  | cons b Γ ih =>
    obtain ⟨t,h,g,e⟩ := ih (a := b ⇒ a) x l u
    cases h with
    | lam h => exact ⟨_,h,g,e⟩

theorem close_info (t : Tm Γ a) (l : Long t) (g : Uses S t) :
    Long (close t) ∧ Uses S (close t) ∧ expense (close t) = expense t + (higher Γ).length := by
  induction Γ generalizing a with
  | nil => exact ⟨l,g,rfl⟩
  | cons b Γ ih =>
    obtain ⟨h,u,z⟩ := ih (.lam t) (.lam l) g
    refine ⟨h,u,?_⟩
    apply z.trans
    rw [higher_cons,expense]
    omega

theorem one_tuple (m : domains Γ (.atom i) ∈ P.palette)
    (o : (domains Γ (.atom i)).order ≤ 6)
    (A : Sub Γ Δ) (ok : ∀ {b} (x : Var Γ b), Uses P.alphabet (A x))
    (x : Tm [] (domains Γ (.atom i))) (l : Long x) (u : Uses P.alphabet x)
    (w : heads (nf (feed A (sub empty x))) ≤ H) :
    ∃ y : Tm [] (domains Γ (.atom i)), Small P H y ∧
      nf (feed A (sub empty y)) = nf (feed A (sub empty x)) := by
  obtain ⟨t,_,u',rfl⟩ := unpack Γ x l u
  have orig := open_feed t A
  rw [orig.same_nf] at w
  obtain ⟨s,K,p,e,n,j,q⟩ := essential A ok t u'
  obtain ⟨a,b,c,g,f⟩ := (eta s p n (Nat.le_refl _) q).1
  have eq := ((b.symm.subst A).trans e).same_nf
  obtain ⟨k,le,z⟩ := cut_exists A a c
  rw [eq] at le
  obtain ⟨m₁,m₂,r,_,small⟩ := parameters Γ m o
  have ctx : Context P Γ.length (flexible (Γ := Γ)) :=
    ⟨m₁,fun y _ => ⟨small y,fun w => False.elim (Nat.not_le_of_lt y.lt w)⟩⟩
  obtain ⟨cl,gu,d⟩ := (cut_bound P k a flexible ctx g f 0).1 c m₂ false
    (fun _ => by change 1 ≤ 4; decide) (Nat.zero_le _)
  obtain ⟨lo,us,cost⟩ := close_info _ cl gu
  refine ⟨_,⟨lo,us,?_⟩,((open_feed _ A).trans (z.trans
    ((b.symm.subst A).trans (e.trans orig.symm)))).same_nf⟩
  rw [cost,width,Nat.succ_mul,Nat.add_mul]
  have kh := Nat.mul_le_mul_right (block P) (Nat.le_trans le w)
  have jh : left K 0 ≤ H := Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans j w)
  have jh' := Nat.mul_le_mul_right (block P) jh
  change expense _ ≤ (k - 0) * block P + left K 0 * block P + 0 at d
  rw [Nat.sub_zero] at d
  omega

end Matching.OnceSix.Rigid
