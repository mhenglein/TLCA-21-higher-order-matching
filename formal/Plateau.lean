import OutputCut
import Windows

/-! Count only recent functions from descents where the observed
    output with a blank stayed unchanged. On a strict increase, the
    first new block itself counts in the new interval. -/
namespace Matching.Frontier
open StretchWidth Visibility Live

variable {Γ : Ctx} {a b : Ty} {m s : Mark} {K : Sig} {k : Nat}

def follow (C : Scope K Γ b) (r : Roles Γ) (s : Mark) (f : Tm Γ (a ⇒ b)) : Mark :=
  if fixed r f = true ∨ a.result ≠ b.result then none
  else if C.cut = (C.right f).cut then some (s.getD Γ.length) else some Γ.length

def check (k : Nat) : {Γ : Ctx} → {a : Ty} → Scope K Γ a → Roles Γ → Bool →
    Mark → Tm Γ a → Bool
  | _,_,_,_,_,s,t@(.var _) => decide (recent s t ≤ k)
  | _,_,_,_,_,_,.con _ => true
  | _,_,C,r,q,s,t@(.lam u) =>
      decide (recent s t ≤ k) && check k C.under (more r q) q s u
  | _,_,C,r,_,s,t@(.app f u) => decide (recent s t ≤ k) &&
      (check k (C.left u) r false s f &&
       check k (C.right f) r (fixed r f) (follow C r s f) u)

def deferred (m s : Mark) (i : Nat) := fresh m i && before s i
def carried (m s : Mark) (t : Tm Γ a) := ((active t).filter (deferred m s)).length

theorem split (m s : Mark) (t : Tm Γ a) :
    recent m t ≤ carried m s t + recent s t := by
  unfold recent carried
  induction active t with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    cases e : fresh m x <;> cases g : fresh s x <;>
      simp only [List.filter_cons,deferred,before,e,g,Bool.not_true,Bool.not_false,
        Bool.and_false,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,
        List.length_cons] <;> omega

def Paired (m s : Mark) (n : Nat) := starts s n ∧ (s = none → m = none)

theorem earlier (p : Paired m s Γ.length) (t : Tm (a :: Γ) b) :
    carried m s t ≤ carried m s (.lam t) := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (unique t))
  intro i h
  obtain ⟨u,z⟩ := List.mem_filter.mp h
  refine List.mem_filter.mpr ⟨mem.mpr (List.mem_filter.mpr ⟨mem.mp u,decide_eq_true ?_⟩),z⟩
  cases s with
  | none => simp [deferred,p.2 rfl,fresh] at z
  | some d =>
    have le : d ≤ Γ.length := p.1
    simp [deferred,before,fresh] at z
    omega

theorem left (m s : Mark) (f : Tm Γ (a ⇒ b)) (u : Tm Γ a) :
    carried m s f ≤ carried m s (.app f u) := by
  apply filtered
  rw [refs]
  exact fun _ h => List.mem_append_left _ h

theorem subset (f : Tm Γ (a ⇒ b)) (u : Tm Γ a) (m s d : Mark)
    (h : ∀ i, i < Γ.length → deferred (some (m.getD Γ.length)) d i = true →
      deferred m s i = true) :
    carried (some (m.getD Γ.length)) d u ≤ carried m s (.app f u) := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (unique u))
  intro i z
  obtain ⟨p,e⟩ := List.mem_filter.mp z
  have v := mem.mp p
  refine List.mem_filter.mpr ⟨mem.mpr ?_,h i (in_scope v) e⟩
  rw [refs]
  exact List.mem_append_right _ v

theorem stayed (f : Tm Γ (a ⇒ b)) (u : Tm Γ a) (m s : Mark) :
    carried (some (m.getD Γ.length)) (some (s.getD Γ.length)) u ≤ carried m s (.app f u) := by
  apply subset
  intro i l
  cases m <;> cases s <;> simp [deferred,before,fresh,Nat.not_le.mpr l]

theorem changed (f : Tm Γ (a ⇒ b)) (u : Tm Γ a) (m : Mark) :
    carried (some (m.getD Γ.length)) (some Γ.length) u ≤ recent m (.app f u) := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (unique u))
  intro i z
  obtain ⟨p,e⟩ := List.mem_filter.mp z
  have v := mem.mp p
  refine List.mem_filter.mpr ⟨mem.mpr ?_,?_⟩
  · rw [refs]
    exact List.mem_append_right _ v
  · have l := in_scope v
    cases m with
    | none => simp [deferred,fresh,Nat.not_le.mpr l] at e
    | some => exact ((Bool.and_eq_true _ _).mp e).1

theorem right (C : Scope K Γ b) (r : Roles Γ) (f : Tm Γ (a ⇒ b)) (u : Tm Γ a)
    (pair : Paired m s Γ.length) (h : carried m s (.app f u) ≤ C.rank * k)
    (p : recent s (.app f u) ≤ k) :
    Paired (enter r m f) (follow C r s f) Γ.length ∧
    carried (enter r m f) (follow C r s f) u ≤ (C.right f).rank * k := by
  rw [enter,follow]
  split
  · refine ⟨⟨Nat.le_refl _,fun _ => rfl⟩,?_⟩
    have z : (active u).filter (deferred none none) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i h
      exact Bool.false_ne_true (List.mem_filter.mp h).2
    simp [carried,z]
  · split
    · next e =>
      refine ⟨⟨pair.1,by simp⟩,Nat.le_trans (stayed f u m s) ?_⟩
      rwa [Scope.rank,← e]
    · next ne =>
      refine ⟨⟨Nat.le_refl _,by simp⟩,Nat.le_trans (changed f u m) ?_⟩
      have w := split m s (.app f u)
      have z := Nat.mul_le_mul_right k (C.advance f ne)
      rw [Nat.succ_mul] at z
      omega

end Matching.Frontier
