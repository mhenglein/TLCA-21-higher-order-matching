import AdvBranchHost

/-! Exactly 2^n static tests for the base answer in a fixed problem.
The lower bound grants both positive and negative answers to tests,
and also grants the entire cellular equivalence class for free. -/
namespace Matching.Adversary.Branch

open Trim Hidden

variable {n : Nat}

def paths : (n : Nat) → List (Path n)
  | 0 => [Fin.elim0]
  | n+1 => (paths n).map (prepend true) ++ (paths n).map (prepend false)

theorem enumerates (u : Path n) : u ∈ paths n := by
  induction n with
  | zero =>
    have e : u = Fin.elim0 := by funext j; exact Fin.elim0 j
    rw [e,paths]
    exact .head _
  | succ n ih =>
    have e : prepend (u 0) (tail u) = u := by funext j; cases j using Fin.cases <;> rfl
    rw [paths,List.mem_append]
    cases h : u 0 <;> rw [h] at e
    · exact Or.inr (List.mem_map.mpr ⟨_,ih _,e⟩)
    · exact Or.inl (List.mem_map.mpr ⟨_,ih _,e⟩)

theorem size (n : Nat) : (paths n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paths,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

theorem distinct (n : Nat) : (paths n).Nodup := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    have k (d : Bool) : ((paths n).map (prepend d)).Nodup := by
      apply List.Pairwise.map _ _ ih
      intro u v h e
      exact h (funext fun j => congrFun e j.succ)
    rw [paths,List.nodup_append]
    refine ⟨k _,k _,?_⟩
    intro a p b q e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp q
    exact Bool.false_ne_true (congrFun e 0).symm

structure Sample (n : Nat) where
  give : Sub (Scope n) []

def rows (n : Nat) : List (Sample n) :=
  (paths n).map (fun u => ⟨supply u empty⟩)

theorem sufficient (n : Nat) :
    (rows n).length = 2^n ∧
    ∀ t : Tm (Scope n) C, wins t ↔ ∀ r ∈ rows n, test r.give t := by
  constructor
  · rw [rows,List.length_map,size]
  · intro t
    rw [fixed_iff,rows,List.forall_mem_map]
    exact ⟨fun h u _ => h u,fun h u => h u (enumerates u)⟩

def equivalent (t v : Tm (Scope n) C) := Cellular.Tracks t v ∧ Cellular.Tracks v t

theorem invisible (u : Path n) : equivalent (base n) (change u) := by
  have p := variants (vars (Γ := Scope n)) u
  have q : Cellular.Tracks (sub vars (change u)) (sub vars (base n)) :=
    apply_tracks (same _) (flow_tracks vars _ _ _ _)
  rw [sub_id,sub_id] at p q
  exact ⟨p,q⟩

def forces (rs : List (Sample n)) :=
  ∀ t : Tm (Scope n) C, equivalent (base n) t →
    (∀ r ∈ rs, test r.give (base n) ↔ test r.give t) → wins t

/-- Any list that recognizes success on the transcript for the base
answer needs a separate row for each path, even with arbitrary B inputs. -/
theorem necessary (rs : List (Sample n)) (h : forces rs) : 2^n ≤ rs.length := by
  have k (u : Path n) : ∃ r ∈ rs, test r.give (base n) ∧ ¬ test r.give (change u) := by
    apply Classical.byContradiction
    intro e
    apply change_loses u
    refine h _ (invisible u) ?_
    intro r m
    constructor
    · intro p
      exact Classical.byContradiction (fun q => e ⟨r,m,p,q⟩)
    · intro p
      exact (base_iff _).mpr ((body_iff _ _ _).mp p).1
  let f (u : Path n) := Classical.choose (k u)
  have fact (u : Path n) : f u ∈ rs ∧ test (f u).give (base n) ∧ ¬ test (f u).give (change u) :=
    Classical.choose_spec (k u)
  have d : ((paths n).map f).Nodup := by
    apply List.Pairwise.map _ _ (distinct n)
    intro u v p e
    have m : ¬ test (f u).give (change v) := by rw [e]; exact (fact v).2.2
    exact p (at_most_one _ (fact u).2.1 u v (fact u).2.2 m)
  have sublist : (paths n).map f ⊆ rs := by
    intro r m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact (fact u).1
  simpa only [List.length_map,size] using d.length_le_of_subset sublist

theorem exact_count (n : Nat) :
    ∃ rs : List (Sample n), rs.length = 2^n ∧ forces rs := by
  obtain ⟨m,k⟩ := sufficient n
  refine ⟨rows n,m,fun t _ p => (k t).mpr ?_⟩
  exact fun r h => (p r h).mp ((k _).mp (base_wins n) r h)

end Matching.Adversary.Branch
