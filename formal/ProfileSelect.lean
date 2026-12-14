import ProfileModes

/-! Choose one mask per unknown. Aggregate over a computable list of
raw queries. Success and membership in the generated domain need only
be used in the proof of the bound. -/
namespace Matching.Profile

open CallDemand (Query ask queries)
open CallCode
open Visibility (heads)

variable {a : Ty} {F : Frame} {D : Closed} {A : Scheme} {P : Problem}

def cap (F : Frame) (a : Ty) := (queries F a).length * peak (F.pool.map heads)
def enable (L : List Nat) : Mask := fun k => decide (k ∈ L)

theorem join {v : Family F a} (p : Covers D F a v) (qs : List (Query F a)) :
    ∃ L : List Nat, L.length ≤ qs.length * peak (F.pool.map heads) ∧
      ∀ m, Keeps m L → ∀ q ∈ qs, Supplied F a q → ∀ c, D.test a.result (slot F a q) c →
        ask F a (v full) q = some c → ask F a (v m) q = some c := by
  induction qs with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ _ h => nomatch h⟩
  | cons q qs ih =>
    obtain ⟨L,b,h⟩ := ih
    by_cases w : Supplied F a q ∧ ∃ c, D.test a.result (slot F a q) c ∧
        ask F a (v full) q = some c
    · obtain ⟨u,c,t,e⟩ := w
      obtain ⟨M,r,k⟩ := p _ u _ t e
      refine ⟨L ++ M,?_,?_⟩
      · rw [List.length_append,List.length_cons,Nat.succ_mul]
        exact Nat.add_le_add b (Nat.le_trans r
          (le_peak (List.mem_map.mpr ⟨_,(present e).2,rfl⟩)))
      · intro m s y i a d g f
        rcases List.mem_cons.mp i with rfl | i
        · rw [e] at f
          cases f
          exact k m (fun _ j => s _ (List.mem_append_right _ j))
        · exact h m (fun _ j => s _ (List.mem_append_left _ j)) y i a d g f
    · refine ⟨L,Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.le_succ _)),?_⟩
      intro m s y i a d g f
      rcases List.mem_cons.mp i with rfl | i
      · exact False.elim (w ⟨a,_,g,f⟩)
      · exact h m s y i a d g f

theorem select (t : Tm [] a) (ok : ∀ b, Permitted D (A b)) (F : Frame) :
    ∃ L : List Nat, L.length ≤ cap F a ∧
      Rel F (CarriesAll F D) a (F.denote t) (F.denote (trim A (enable L) t)) := by
  obtain ⟨L,w,h⟩ := join (trimmed t ok) (queries F a)
  have keep : Keeps (enable L) L := fun _ j => decide_eq_true j
  have e : trim A full t = t := original _ _ _
  refine ⟨L,w,diagonal (denoted _ _) (denoted _ _) (all_kept ?_)⟩
  intro q u c s k
  exact h _ keep q (present k).1 u c s (by rw [e]; exact k)

theorem replace {σ τ : Candidate P} (p : Solves P σ)
    (h : ∀ {b} (x : Var P.unknowns b),
      Rel (frame P.rhs) (CarriesAll (frame P.rhs) (CallFocus.target P)) b
        ((frame P.rhs).denote (σ x)) ((frame P.rhs).denote (τ x))) : Solves P τ := by
  let F := frame P.rhs
  let B := direct F (CallFocus.target P)
  have u := through B.fixed printed P.lhs (values F σ) (values F τ)
    (fun _ => denoted _ _) (fun _ => denoted _ _) h
  have v := (B.view _).1 _ _ u 0 _ Reach.here
  have eq (s : Candidate P) :
      (F.view P.result).down (eval (headsOf F printed) (values F s) P.lhs) 0 =
        F.observe (sub s P.lhs) := by
    unfold Frame.observe Frame.denote
    rw [eval_sub]; rfl
  rw [eq,eq] at v
  have t := (F.accurate_nf P.rhs).2 ⟨fun _ k => k,Nat.lt_succ_self _⟩
  have w : F.observe (sub σ P.lhs) = some (nf P.rhs) := by
    rw [Frame.observe,(separates P.rhs _).mpr p]
    exact t
  exact conv_iff.mpr ((F.accurate_nf _).1 _ (v w)).symm

end Matching.Profile
