import SideCharge

namespace Matching.Side

open Visit (size Minimum Fixed Valid)
open TraceCut (Trial)
open Matching.Callback (Matches Batch)
open StretchOps (Keep Succeeds count obs)
open Saturation (Form)

/-- Minimal at ground or at a prefix of a head, with ties
settled by the count of variables and constants of nonzero serial. -/
def Least (F : Frame) (A : Sig) (q : Bool) (t : Tm Γ a) :=
  ∀ u, Form u q → Uses A u → Keep F (Fixed Γ) t u → ¬ Drops t u

variable {Γ : Ctx} {A : Sig} {F : Frame} {q : Bool} {a b : Ty} {i : Nat}
  {t : Tm Γ a} {f : Tm Γ (a ⇒ b)} {u : Tm (a :: Γ) b}

theorem Least.first (h : Least F A q (.app f t)) (l : Form (.app f t) q) (g : Uses A t) :
    Least F A false f :=
  fun _ r v k d => h _ (Visit.unite l r (Visit.parts l).2) ⟨v,g⟩
    (k.app (.self _ _ _)) (d.left _)

theorem Least.second (h : Least F A q (.app f t)) (l : Form (.app f t) q) (g : Uses A f) :
    Least F A true t :=
  fun _ r v k d => h _ (Visit.unite l (Visit.parts l).1 r) ⟨g,v⟩
    ((Keep.self _ _ _).app k) (d.right _)

theorem Least.enter (h : Least F A true (.lam u)) : Least F A true u :=
  fun _ l g v d => h _ (Long.lam l) g
    (Keep.lam (fun p _ => v p (Visit.regular p))) d

theorem Select.least {x : Tm Γ b} (p : Select x t) (h : Least F A q t)
    (l : Form t q) (g : Uses A t) : Least F A true x := by
  induction p generalizing q with
  | right => exact h.second l g.1
  | left _ _ ih => exact ih (h.first l g.2) (Visit.parts l).1 g.1

theorem pick {t : Tm Γ (.atom i)} (l : Long t) (g : Uses A t)
    (ps : List (Trial Γ)) (s : ∀ p ∈ ps, Succeeds F t p) :
    ∃ u, Long u ∧ Uses A u ∧ Matches ps t u ∧ Minimum A ps u ∧ Least F A true u := by
  obtain ⟨v,y,j,p,m⟩ := Visit.minimum ps l g
  let ok (w : Tm Γ (.atom i)) :=
    Long w ∧ Uses A w ∧ Matches ps v w ∧ size w = size v
  obtain ⟨u,⟨h,b,w,e⟩,z⟩ := CompleteHead.least weight (ok := ok)
    ⟨v,y,j,fun _ _ => .refl _,rfl⟩
  have a : Matches ps t u := fun r k => (p r k).trans (w r k)
  have least : Minimum A ps u := fun t j k r => Nat.le_trans (Nat.le_of_eq e)
    (m _ j k (fun q n => (w q n).trans (r q n)))
  refine ⟨_,h,b,a,least,?_⟩
  intro t' o c q d
  have agree : Matches ps u t' := by
    intro r k
    apply q.test (Visit.regular r)
    have eq := (a r k).semantic F.interp F.env
    unfold Succeeds Frame.observe Frame.denote
    rw [← eq]
    exact s r k
  rcases d with f|⟨f,r⟩
  · exact Nat.not_lt_of_le (least _ o c agree) f
  · exact Nat.not_lt_of_le (z _ ⟨o,c,fun i k => (w i k).trans (agree i k),f.trans e⟩) r

end Matching.Side
