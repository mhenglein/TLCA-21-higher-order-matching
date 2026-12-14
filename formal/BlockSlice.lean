import BlockCore

/-! Extract many essential labels at a fixed query signature and
fixed values for all designated root arguments. -/
namespace Matching.Block

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {U Γ : Ctx} {a A : Ty}
  {n m p d : Nat} {h : 2 ≤ d} {S : Space F K h U m p n}
  {e : Env F n Γ} {v : Fin n → F.Value a} {R : List (Entry F m)}

def Many (D : Fin m → Prop) (b : Nat) :=
  ¬ ∃ L : List (Fin m), L.length ≤ b ∧ ∀ g, D g → g ∈ L

theorem pick_slice {X : Type} (V : List X) {D : Fin m → Prop} (f : Fin m → X)
    (r : ∀ g, f g ∈ V) {b} (enough : Many D (V.length * b)) :
    ∃ x, Many (fun g => D g ∧ f g = x) b := by
  apply Classical.byContradiction
  intro no
  let P := fun x (L : List (Fin m)) => ∀ g, D g ∧ f g = x → g ∈ L
  have one : ∀ x ∈ V, ∃ L, L.length ≤ b ∧ P x L :=
    fun x _ => Classical.byContradiction fun nothere => no ⟨x,nothere⟩
  obtain ⟨L,len,y⟩ := gather V P b one (fun _ _ _ inc z g h => inc (z g h))
  exact enough ⟨L,len,fun g h => y _ (r g) g ⟨h,rfl⟩⟩

def size (F : Frame) (U : Ctx) := 1 + (U.map fun t => (F.table t).rows.length).sum

theorem pick_value {D : Fin m → Prop} (f : Fin m → F.Value a) (mem : a ∈ U)
    {b} (r : Many D (size F U * b)) : ∃ x, Many (fun g => D g ∧ f g = x) b := by
  apply pick_slice (F.table a).rows f (fun g => (F.table a).covers (f g))
  rintro ⟨L,len,w⟩
  apply r
  refine ⟨L,Nat.le_trans len (Nat.mul_le_mul_right _ ?_),w⟩
  exact Nat.le_trans (sum_bound (fun t => (F.table t).rows.length) mem) (Nat.le_add_left _ _)

theorem fixed_roots (R : List (Entry F m)) {D : Fin m → Prop} {b}
    (r : Many D (size F U ^ R.length * b)) :
    ∃ E, Many E b ∧ (∀ g, E g → D g) ∧
      ∀ g j, E g → E j → ∀ w ∈ R, w.1 ∈ U → w.2 g = w.2 j := by
  induction R generalizing D with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.one_mul] at r
    exact ⟨D,r,fun _ h => h,fun _ _ _ _ _ p => nomatch p⟩
  | cons w R ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ (size F U),Nat.mul_assoc] at r
    by_cases h : w.1 ∈ U
    · obtain ⟨x,good⟩ := pick_value w.2 h r
      obtain ⟨E,z,k,eq⟩ := ih good
      refine ⟨E,z,fun g y => (k g y).1,?_⟩
      intro g j u v a m t
      rcases List.mem_cons.mp m with rfl | p
      · exact (k _ u).2.trans (k _ v).2.symm
      · exact eq g j u v _ p t
    · have p : 0 < size F U := Nat.add_pos_left (by decide) _
      have sub : Many D (size F U ^ R.length * b) := by
        rintro ⟨L,len,k⟩
        exact r ⟨L,Nat.le_trans len (Nat.le_mul_of_pos_left _ p),k⟩
      obtain ⟨E,z,k,eq⟩ := ih sub
      refine ⟨E,z,k,?_⟩
      intro g j u v a m t
      rcases List.mem_cons.mp m with rfl | i
      · contradiction
      · exact eq g j u v _ i t

theorem same_signature (c : Context S A R e) (l : n ≤ d) (crit : Critical A a)
    (r : Admits F K e a v none) (z : AllSmall S A e a v)
    {L : List (Key F m a)} (b : Core S e a v L) {k : Nat}
    (len : (queries F a).length * k ≤ m) :
    ∃ q : Query F a, Many (fun g => (g,signatureOf F a q) ∈ L) k := by
  apply Classical.byContradiction
  intro no
  let P := fun q (B : List (Key F m a)) =>
    ∀ g, (g,signatureOf F a q) ∈ L → (g,signatureOf F a q) ∈ B
  have one : ∀ q ∈ queries F a, ∃ B, B.length ≤ k ∧ P q B := by
    intro q _
    have t : ¬ Many (fun g => (g,signatureOf F a q) ∈ L) k := fun bad => no ⟨q,bad⟩
    obtain ⟨u,lt,w⟩ := Classical.byContradiction t
    exact ⟨u.map (fun g => (g,signatureOf F a q)),by simpa using lt,
      fun g h => List.mem_map.mpr ⟨g,w g h,rfl⟩⟩
  obtain ⟨B,u,w⟩ := gather _ P k one (fun _ _ _ inc o g h => inc (o g h))
  obtain ⟨t,ut,x⟩ := small_lists c l crit r z B (Nat.le_trans u len)
  exact b.1 ⟨t,ut,fun i q h y => x i q h (w _ (listed h) _ y)⟩

end Matching.Block
