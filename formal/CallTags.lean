import CallBound
import Neutral

/-! Enumerate the exact support on a given long answer. An occurrence is
    a variable or a constant in one component. No dynamic copy receives a
    new tag. -/

namespace Matching.Permissions

variable {a : Ty} {Γ : Ctx} {x z : Tag} {P : Problem} {σ : Candidate P}

def positions (z : Tag) : Code → List Tag
  | .app _ f t => positions (step false z) f ++ positions (step true z) t
  | .lam t => positions (step false z) t
  | _ => [z]

theorem address {t : Code} (h : x ∈ positions z t) :
    x.1 = z.1 ∧ ∃ b, x.2.reverse = z.2.reverse ++ b := by
  induction t generalizing z with
  | var | con =>
    simp only [positions,List.mem_singleton] at h
    exact h ▸ ⟨rfl,[],by simp⟩
  | app _ _ _ l r =>
    rcases List.mem_append.mp h with w|w
    · obtain ⟨p,b,q⟩ := l w
      exact ⟨p,false :: b,by simpa only [step,List.reverse_cons,List.append_assoc,List.singleton_append] using q⟩
    · obtain ⟨p,b,q⟩ := r w
      exact ⟨p,true :: b,by simpa only [step,List.reverse_cons,List.append_assoc,List.singleton_append] using q⟩
  | lam _ ih =>
    obtain ⟨p,b,q⟩ := ih (z := step false z) h
    exact ⟨p,false :: b,by simpa only [step,List.reverse_cons,List.append_assoc,List.singleton_append] using q⟩

theorem unique (z : Tag) (t : Code) : (positions z t).Nodup := by
  induction t generalizing z with
  | var | con => simp [positions]
  | lam _ ih => exact ih _
  | app _ _ _ l r =>
    refine List.nodup_append.mpr ⟨l _,r _,?_⟩
    rintro x h _ p rfl
    obtain ⟨_,b,q⟩ := address h
    obtain ⟨_,c,w⟩ := address p
    have e := q.symm.trans w
    simp [step] at e

def tags : {Γ : Ctx} → Sub Γ [] → List Tag
  | [], _ => []
  | _ :: Γ, s => positions (Γ.length,[]) (code (s .vz)) ++ tags (fun x => s (.vs x))

theorem component (s : Sub Γ []) :
    (tags s).Nodup ∧ ∀ z ∈ tags s, z.1 < Γ.length := by
  induction Γ with
  | nil => simp [tags]
  | cons a Γ ih =>
    obtain ⟨n,b⟩ := ih (fun x => s (.vs x))
    constructor
    · refine List.nodup_append.mpr ⟨unique _ _,n,?_⟩
      rintro x h _ w rfl
      exact (Nat.ne_of_lt (b x w)) (address h).1
    · intro z h
      rcases List.mem_append.mp h with l|r
      · rw [(address l).1]
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (b _ r)

theorem locate (s : Sub Γ []) (i : Var Γ a) :
    positions (i.level,[]) (code (s i)) ⊆ tags s := by
  induction i with
  | vz => exact fun _ p => List.mem_append_left _ p
  | vs i ih => exact fun _ p => List.mem_append_right _ (ih (fun x => s (.vs x)) p)

theorem agrees (j : Nat) (t : Tm Γ a) (e : Env Γ) (z : Tag) (m n : Mask)
    (h : ∀ x ∈ positions z (code t), m x = n x) :
    answer j m e z t = answer j n e z t := by
  induction t generalizing z with
  | var | con => simp only [answer,h z List.mem_cons_self]
  | app f t l r =>
    rw [answer,answer,l e _ (fun x p => h x (List.mem_append_left _ p)),
      r e _ (fun x p => h x (List.mem_append_right _ p))]
  | lam _ ih => exact funext (fun x => ih (add x e) _ h)

def needed (P : Problem) (σ : Candidate P) :=
  (tags σ).filter (fun x => decide
    (run (high (nf P.rhs)) (Exposure.normal P.lhs) σ (except x) ≠ nf P.rhs))

theorem typed (P : Problem) : Normal P (Exposure.normal P.lhs) := by
  obtain ⟨e,l⟩ := Exposure.correct P.lhs
  exact ⟨e,l,((Tally.long_code _).1 l).symm.trans e.same_nf.symm⟩

theorem listed (s : Solves P σ) (l : LongAnswers P σ)
    (h : ¬ Hits P (Exposure.normal P.lhs) σ (except x)) : x ∈ tags σ := by
  apply Decidable.byContradiction
  intro ne
  have eq : @assign P.unknowns (high (nf P.rhs)) σ (except x) =
      @assign P.unknowns (high (nf P.rhs)) σ (fun _ => true) := by
    funext _ i _
    apply agrees
    intro y p
    exact decide_eq_true (show y ≠ x from fun e => ne (e ▸ locate σ i p))
  apply h
  unfold Hits run
  rw [eq]
  obtain ⟨_,_,u⟩ := support (typed P) l s
  exact (u _).mpr (fun _ _ => rfl)

theorem compute (s : Solves P σ) (l : LongAnswers P σ) :
    (needed P σ).Nodup ∧ (needed P σ).length ≤ budget P ∧
    ∀ m, Hits P (Exposure.normal P.lhs) σ m ↔ Covers m (needed P σ) := by
  obtain ⟨xs,d,w⟩ := support (typed P) l s
  have eq (x : Tag) : x ∈ needed P σ ↔ x ∈ xs := by
    have e : ¬ Hits P (Exposure.normal P.lhs) σ (except x) ↔ x ∈ xs := by
      rw [w,except_iff]
      exact ⟨Decidable.byContradiction,fun u p => p u⟩
    rw [needed,List.mem_filter,decide_eq_true_eq,← e]
    exact ⟨And.right,fun h => ⟨listed s l h,h⟩⟩
  have n : (needed P σ).Nodup := List.Pairwise.filter _ (component σ).1
  refine ⟨n,Nat.le_trans (n.length_le_of_subset (fun _ p => (eq _).mp p)) d,?_⟩
  intro m
  simp only [w,Covers,eq]

end Matching.Permissions
