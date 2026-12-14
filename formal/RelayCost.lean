import RelayTerms

/-! One list of depths for a whole suite. First prune at one
rigid depth using the original positive tests. Then combine all
the supports on that pruned term and use the existing cost proof. -/
namespace Matching.Relay

open Profile (Scheme Keeps FundedAt Small enable initial left fuel)
open Visibility (layer heads largest)
open Positive (Probe ask Passes hitCount SuiteBound)

variable {a : Ty} {F : Frame} {P : Problem} {t : Tm [] a} {A : Scheme} {r : Nat → Nat}

theorem combined (A : Scheme) (l : Prefix t) (ps : List (Probe a))
    (h : ∀ p ∈ ps, nf (ask p t) ∈ F.pool) :
    ∃ L : List Nat, L.length ≤ 2 * (ps.length * peak (F.pool.map heads)) ∧
      ∀ m, Keeps m L → Passes t (Profile.trim A m t) ps := by
  induction ps with
  | nil => exact ⟨[],Nat.zero_le _,by intro _ _ _ n; cases n⟩
  | cons p ps ih =>
    obtain ⟨S,d,q⟩ := probe_support A _ l p
    obtain ⟨T,k,w⟩ := ih (fun u i => h u (List.mem_cons_of_mem _ i))
    have le : heads (nf (ask p t)) ≤ peak (F.pool.map heads) :=
      le_peak (List.mem_map.mpr ⟨_,h p List.mem_cons_self,rfl⟩)
    refine ⟨T ++ S,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul ps.length]; omega
    · intro m v u i
      rcases List.mem_cons.mp i with rfl | j
      · exact q _ (fun _ e => v _ (List.mem_append_right _ e))
      · exact w _ (fun _ e => v _ (List.mem_append_left _ e)) _ j

def stock (P : Problem) := peak (P.unknowns.map (hitCount (frame P.rhs)))

def budget (P : Problem) (r : Nat → Nat) :=
  (stock P + 2 * stock P + 1) * largest P (countFunctions r)

theorem save {L : List Nat} {k : Nat} (m : a ∈ P.unknowns) (w : FundedAt A r a)
    (g : Uses P.alphabet t) (l : Long t) (h : k ≤ stock P) (z : L.length ≤ 2 * stock P) :
    Small P.alphabet (budget P r) (Profile.trim A (enable L) (layer t (some k))) := by
  have mem : a ∈ P.palette :=
    List.mem_flatMap.mpr ⟨a,List.mem_append_left _ m,a.mem_pieces⟩
  have c : Profile.Context P r Visibility.closedRoles initial := ⟨by simp,by intro _ x; cases x⟩
  apply (Profile.root L k t _ _ c g l mem w).weaken
  have d : left L 0 ≤ 2 * stock P := Nat.le_trans (List.length_filter_le _ _) z
  unfold budget fuel
  rw [Nat.sub_zero,Nat.succ_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ d))
    (Visibility.weight_le _ mem)

theorem suite (m : a ∈ P.unknowns) (w : FundedAt A r a) : SuiteBound P a (budget P r) := by
  intro t l g ps s
  obtain ⟨k,h,q⟩ := Positive.suite_layer l s
  have n : hitCount (frame P.rhs) a ≤ stock P := le_peak (List.mem_map.mpr ⟨a,m,rfl⟩)
  have u (p : Probe a) (i : p ∈ ps) :
      nf (ask p (layer t (some k))) ∈ (frame P.rhs).pool := by
    rw [← conv_iff.mp (q p i)]
    exact (s.2 p i).2
  obtain ⟨L,z,j⟩ := combined A (retains_prefix t l _ k) ps u
  have v := j (enable L) (fun _ h => decide_eq_true h)
  obtain ⟨x,e,b,c,d⟩ := save m w g l (Nat.le_trans h n)
    (Nat.le_trans z (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.mul_le_mul_right _ s.1) n)))
  refine ⟨x,b,c,d,?_⟩
  intro p i
  exact (q p i).trans ((v p i).trans (congr_args p.args (.rename Positive.top e)))

end Matching.Relay
