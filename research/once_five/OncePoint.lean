import OnceSupport
import HeadLabels

/-! Compress an arbitrary closed solution at its one actual tuple.
Use the model of the whole target. -/
namespace Matching.OnceFive
open Ground Interpolation
open Visibility (heads)
variable {Γ Δ Ξ : Ctx} {a b T : Ty} {i j H : Nat} {P : Problem}

def budget (P : Problem) (H : Nat) := (H+1) * block P

theorem at_spare {t : Tm Γ a} (q : Uses [] t) : trim [] t = t := by
  induction t with
  | var => rfl
  | @con Γ a i =>
    rcases (show Allowed [] a i from q) with e | ⟨_,rfl,rfl⟩
    · cases e
    · rfl
  | app _ _ l r => rw [trim,l q.1,r q.2]
  | lam _ v => rw [trim,v q]

theorem open_feed (t : Tm Γ a) (A : Sub Γ Δ) :
    Conv (feed A (sub empty (close t))) (sub A t) := by
  induction Γ generalizing a with
  | nil => rw [empty_unique A empty]; exact .refl _
  | cons b Γ ih =>
    let τ : Sub Γ Δ := fun i => A (.vs i)
    have step := Conv.app (ih (.lam t) τ) (Conv.refl (A .vz))
    have e := Conv.beta (sub (slift τ) t) (A .vz)
    have h : sub (single (A .vz)) (sub (slift τ) t) = sub A t := by
      rw [sub_sub]
      congr 1
      funext _ i
      cases i with
      | vz => rfl
      | vs i =>
        rw [slift,sub_ren]; exact sub_id (τ i)
    rw [h] at e
    exact step.trans e

theorem unpack_long (Γ : Ctx) (x : Tm [] (domains Γ a)) (l : Long x) (u : Uses [] x) :
    ∃ t : Tm Γ a, Long t ∧ Uses [] t ∧ close t = x := by
  induction Γ generalizing a with
  | nil => exact ⟨x,l,u,rfl⟩
  | cons b Γ ih =>
    obtain ⟨t,h,g,e⟩ := ih (a := b ⇒ a) x l u
    cases h with
    | lam h => exact ⟨_,h,g,e⟩

theorem domainInfo (Γ : Ctx) (m : domains Γ a ∈ P.palette)
    (o : (domains Γ a).order ≤ 5) :
    Γ ⊆ P.palette ∧ a ∈ P.palette ∧ (higher Γ).length + a.arity ≤ block P ∧
    a.order ≤ 5 ∧ ∀ {b} (_ : Var Γ b), b.order ≤ 4 := by
  induction Γ generalizing a with
  | nil =>
    exact ⟨by simp,m,by rw [higher,List.length_nil,Nat.zero_add]; exact le_peak (List.mem_map.mpr ⟨_,m,rfl⟩),o,by intro _ x; cases x⟩
  | cons t Γ ih =>
    obtain ⟨g,v,w,p,r⟩ := ih (a := t ⇒ a) m o
    obtain ⟨l,h⟩ := palette_closed v
    obtain ⟨d,e⟩ := Nat.max_le.mp p
    refine ⟨extendCtx g l,h,?_,e,?_⟩
    · rw [higher_cons]
      rw [Ty.arity] at w
      cases t <;> simp only [charge] <;> omega
    · intro b x
      cases x with
      | vz => omega
      | vs x => exact r x

theorem closeCan (Γ : Ctx) {t : Tm Γ a} (z : Stable P (budget P H) j)
    (m : domains Γ a ∈ P.palette) (o : (domains Γ a).order ≤ 5)
    (v : Can P j t) : Can P j (close t) := by
  induction Γ generalizing a with
  | nil => exact v
  | cons b Γ ih =>
    obtain ⟨c,r,w,_⟩ := domainInfo Γ (a := b ⇒ a) m o
    have g : Room P (budget P H) Γ := by
      refine ⟨c,?_⟩
      rw [budget,Nat.succ_mul]
      omega
    exact ih m o (bind z g r v)

theorem point (z : Stable P (budget P H) j)
    (m : domains Γ (.atom i) ∈ P.palette) (o : (domains Γ (.atom i)).order ≤ 5)
    (A : Sub Γ Δ) (pure : ∀ {a} (x : Var Γ a), Uses [] (A x))
    (x : Tm [] (domains Γ (.atom i))) (l : Long x) (u : Uses [] x)
    (w : heads (nf (feed A (sub empty x))) ≤ H) :
    ∃ y : Tm [] (domains Γ (.atom i)), Can P j y ∧
      nf (feed A (sub empty y)) = nf (feed A (sub empty x)) := by
  obtain ⟨t,l',u',rfl⟩ := unpack_long Γ x l u
  have orig := open_feed t A
  rw [orig.same_nf] at w
  obtain ⟨K,k,q⟩ := restore (t := t) A (.refl _)
  obtain ⟨c,v,r,_,small⟩ := domainInfo Γ m o
  have g : Room P (budget P H) Γ := by
    refine ⟨c,?_⟩
    rw [budget,Nat.succ_mul]
    omega
  have env : Pair P (budget P H) j vars (fun x => sub blank (A x)) := by
    intro a y
    refine ⟨c y.mem,small y,pack z g (c y.mem) (.var y),?_⟩
    intro Ξ ρ s
    rw [ren_sub]
    conv => rhs; arg 2; rw [← at_spare (pure y)]
    apply pure_red z _ _ s
    intro b i
    simp only [blank,ren_spare]
    exact spare_red z s _
  have charge : (higher Γ).length + fee P K 0 + Charge true (.atom i) ≤ budget P H := by
    have a : left K 0 ≤ H := Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans k w)
    have b := Nat.mul_le_mul_right (block P) a
    rw [budget,Nat.succ_mul]
    simp only [fee,Charge,ite_true,Ty.arity]
    omega
  have h := (compile z K t u' _ _ env g 0).1 l' v (by change 1 ≤ 3; decide) true charge
  exact ⟨_,closeCan Γ z m o h,((open_feed _ A).trans (q.trans orig.symm)).same_nf⟩

end Matching.OnceFive
