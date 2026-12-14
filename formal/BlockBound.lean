import BlockRelation

/-! At fixed higher inputs, sum the supports of the successful
observations. The bound is independent of the number of variables. -/
namespace Matching.Block

open Rows CallSource CallDemand Visibility

variable {F : Frame} {K : Sig} {U : Ctx} {a : Ty} {n m p d : Nat}
  {h : 2 ≤ d} {S : Space F K h U m p n} {g : Fin m} {l : n ≤ d}

def weight (F : Frame) := (F.pool.map heads).sum

def span (F : Frame) (a : Ty) := (queries F a).length * weight F

def capacity (F : Frame) (U : Ctx) (m : Nat) := m * (U.map (span F)).sum + 1

theorem sum_bound {X : Type} {x : X} {L : List X} (g : X → Nat) (r : x ∈ L) :
    g x ≤ (L.map g).sum := by
  induction L with
  | nil => cases r
  | cons y l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp r with rfl | p
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih p) (Nat.le_add_left _ _)

theorem gather {X Y : Type} (L : List X) (P : X → List Y → Prop) (b : Nat)
    (one : ∀ x ∈ L, ∃ J, J.length ≤ b ∧ P x J)
    (mono : ∀ x J J', J ⊆ J' → P x J → P x J') :
    ∃ J : List Y, J.length ≤ L.length * b ∧ ∀ x ∈ L, P x J := by
  induction L with
  | nil => exact ⟨[],Nat.zero_le _,fun _ p => nomatch p⟩
  | cons x l ih =>
    obtain ⟨A,u,s⟩ := one x List.mem_cons_self
    obtain ⟨B,v,t⟩ := ih (fun _ z => one _ (List.mem_cons_of_mem _ z))
    refine ⟨A ++ B,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ b]
      exact Nat.add_le_add u v
    intro y r
    rcases List.mem_cons.mp r with rfl | r
    · exact mono _ _ _ (fun _ e => List.mem_append_left _ e) s
    · exact mono _ _ _ (fun _ e => List.mem_append_right _ e) (t y r)

theorem trace {v : Fin n → F.Value a} (r : Lift (system S g l) a () v)
    {q : Query F a} (u : Valid F K h a q) (i : Fin n) (gi : S.label i = g)
    {c : Code} (e : ask F a (v i) q = some c) :
    ∃ J : List (Fin p), J.length ≤ weight F ∧
      ∀ x y, S.label x = g → S.label y = g → Same S J x y →
        ask F a (v x) q = ask F a (v y) q := by
  induction a with
  | atom t =>
    obtain ⟨J,b,f⟩ := r q i gi c e
    have mem : c ∈ F.pool := by
      change F.read (v i) q = _ at e
      unfold Frame.read at e
      split at e
      · obtain ⟨j,_,rfl⟩ := Option.map_eq_some_iff.mp e
        exact j.property
      · contradiction
    exact ⟨J,Nat.le_trans b (sum_bound heads mem),f⟩
  | arr _ _ _ ih =>
    exact ih (invoke r (constant u.1 S g l)) u.2 e

def Controls (S : Space F K h U m p n) (v : Fin n → F.Value a)
    (g : Fin m) (q : Query F a) (J : List (Fin p)) :=
  Valid F K h a q → ∀ x y, S.label x = g → S.label y = g → Same S J x y →
    Keeps F a (v x) (v y) q

theorem block_bound {v : Fin n → F.Value a} (r : Lift (system S g l) a () v) :
    ∃ J : List (Fin p), J.length ≤ span F a ∧ ∀ q, Controls S v g q J := by
  have one (q : Query F a) :
      ∃ J : List (Fin p), J.length ≤ weight F ∧ Controls S v g q J := by
    by_cases z : Valid F K h a q ∧ ∃ i, S.label i = g ∧ ∃ c, ask F a (v i) q = some c
    · obtain ⟨ok,i,gi,c,e⟩ := z
      obtain ⟨J,b,f⟩ := trace r ok i gi e
      exact ⟨J,b,fun _ x y u w s _ p => (f x y u w s).symm.trans p⟩
    · exact ⟨[],Nat.zero_le _,fun ok x _ u _ _ c e => (z ⟨ok,x,u,c,e⟩).elim⟩
  obtain ⟨J,b,p⟩ := gather (queries F a) (Controls S v g) (weight F)
    (fun q _ => one q) (fun _ _ _ sub f ok x y u w s =>
      f ok x y u w (fun j r => s j (sub r)))
  exact ⟨J,b,fun q ok => p q (listed ok) ok⟩

def Free (S : Space F K h U m p n) (v : Fin n → F.Value a) (j : Fin p) :=
  ∀ i l, S.label i = S.label l → (∀ k, k ≠ j → ∀ t, S.get t k i = S.get t k l) →
    ∀ q, Valid F K h a q → Keeps F a (v i) (v l) q

theorem available {v : Fin n → F.Value a} (big : capacity F U m ≤ p) (t : a ∈ U)
    (r : ∀ g, Lift (system S g l) a () v) : ∃ j, Free S v j := by
  obtain ⟨J,b,z⟩ := gather (List.finRange m)
    (fun g J => ∀ q, Controls S v g q J) (span F a)
    (fun g _ => block_bound (r g)) (fun _ _ _ sub f q ok x y u w s =>
      f q ok x y u w (fun j r => s j (sub r)))
  rw [List.length_finRange] at b
  have lt : J.length < p := Nat.lt_of_lt_of_le (Nat.succ_le_succ
    (Nat.le_trans b (Nat.mul_le_mul_left _ (sum_bound (span F) t)))) big
  have ex : ∃ j : Fin p, j ∉ J := by
    apply Classical.byContradiction
    intro no
    have len := (List.nodup_finRange p).length_le_of_subset (l₂ := J)
      (fun j _ => Classical.byContradiction fun q => no ⟨j,q⟩)
    rw [List.length_finRange] at len
    exact Nat.not_le_of_lt lt len
  obtain ⟨j,u⟩ := ex
  refine ⟨j,?_⟩
  intro i l e f q ok
  exact z (S.label i) (List.mem_finRange _) q ok i l rfl e.symm
    (fun k hk => f k (fun z => u (z ▸ hk)))

end Matching.Block
