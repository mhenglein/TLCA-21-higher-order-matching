import BlockSlice

/-! A missed negative forces a triangular pattern of arbitrary length
on essential groups at a single signature. Each split uses an actual
function variable whose type is at odd argument depth at least three. -/
namespace Matching.Block

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {U Γ : Ctx} {a A : Ty}
  {n m p d : Nat} {h : 2 ≤ d} {S : Space F K h U m p n}
  {e : Env F n Γ} {v : Fin n → F.Value a} {R : List (Entry F m)}

def Chain (S : Space F K h U m p n) (A : Ty) (e : Env F n Γ) :
    Nat → (Fin m → Prop) → Prop
  | 0, D => ∃ g, D g
  | q+1, D =>
    ∃ g, D g ∧ ∃ t ∈ U, Deep A t ∧ Arrow t ∧ ∃ w : Var Γ t, ∃ f : Fin m → F.Value t,
      (∀ i, e i w = f (S.label i)) ∧ ∃ x, ∃ obs, Valid F K h t obs ∧
        ask F t (f g) obs ≠ ask F t x obs ∧
        Chain S A e q (fun j => D j ∧ f j = x)

theorem chain_of_many (c : Context S A R e) (l : n ≤ d) (r : Admits F K e a v none)
    {L : List (Key F m a)} (b : Core S e a v L) {s : Query F a}
    (q : Nat) {D : Fin m → Prop} (enough : Many D (size F U ^ q))
    (mem : ∀ g, D g → (g,s) ∈ L)
    (fixed : ∀ g j, D g → D j → ∀ w ∈ R, w.1 ∈ U → w.2 g = w.2 j) :
    Chain S A e q D := by
  induction q generalizing D with
  | zero =>
    apply Classical.byContradiction
    intro no
    exact enough ⟨[],Nat.zero_le _,fun g z => False.elim (no ⟨g,z⟩)⟩
  | succ q ih =>
    have pos : 0 < size F U := Nat.add_pos_left (by decide) _
    have one : ∃ g, D g := by
      apply Classical.byContradiction
      intro no
      exact enough ⟨[],Nat.zero_le _,fun g z => False.elim (no ⟨g,z⟩)⟩
    obtain ⟨g,hg⟩ := one
    have two : ∃ j, D j ∧ g ≠ j := by
      apply Classical.byContradiction
      intro no
      refine enough ⟨[g],Nat.pow_pos pos,?_⟩
      intro j z
      have eq : g = j := Classical.byContradiction fun ne => no ⟨j,z,ne⟩
      exact eq ▸ List.mem_cons_self
    obtain ⟨j,hj,ne⟩ := two
    obtain ⟨t,ht,deep,ar,w,f,y,ins,u⟩ :=
      distinguish c l r b (mem g hg) (mem j hj) ne (fixed g j hg hj)
    rw [Nat.pow_succ,Nat.mul_comm] at enough
    obtain ⟨x,z⟩ := pick_value f ht enough
    have rest := ih z (fun i p => mem i p.1) (fun i k p a => fixed i k p.1 a.1)
    obtain ⟨obs,ok,ne⟩ := different (ins g) (ins j) u
    by_cases eq : ask F t (f g) obs = ask F t x obs
    · exact ⟨j,hj,t,ht,deep,ar,w,f,y,x,obs,ok,fun v => ne (eq.trans v.symm),rest⟩
    · exact ⟨g,hg,t,ht,deep,ar,w,f,y,x,obs,ok,eq,rest⟩

def volume (F : Frame) (U : Ctx) := (U.map fun t => (queries F t).length).sum

def Growth (S : Space F K h U m p n) (A : Ty) (q : Nat) :=
  ∃ (Γ : Ctx) (e : Env F n Γ) (R : List (Entry F m)), R.length ≤ A.arity ∧
    Context S A R e ∧ ∃ a ∈ U, Critical A a ∧
    (∃ b, Domain b a ∧ Arrow b ∧ ∃ x, Inside F K h b x ∧ ¬ Passive F K h b x) ∧
    ∃ v : Fin n → F.Value a, Admits F K e a v none ∧ AllSmall S A e a v ∧
      ¬ Supported F K h e a v ∧
      ∃ L, m < L.length ∧ L.length ≤ m * (queries F a).length ∧ Core S e a v L ∧
      ∃ s, ∃ D : Fin m → Prop, (∀ g, D g → (g,s) ∈ L) ∧
        (∀ g j, D g → D j → ∀ w ∈ R, w.1 ∈ U → w.2 g = w.2 j) ∧
        Chain S A e q D

theorem grow {P : Problem} {S : Space F P.alphabet h P.palette m p n}
    (l : n ≤ d) (b : Obstruction S A) (q : Nat)
    (len : volume F P.palette * size F P.palette ^ (A.arity + q) ≤ m) :
    Growth S A q := by
  obtain ⟨Γ,e,R,rl,c,a,ha,crit,v,r,z,no⟩ := b
  obtain ⟨L,big,small,y⟩ := core_exists c l crit r z no
  refine ⟨Γ,e,R,rl,c,a,ha,crit,nonpassive c l r z no,v,r,z,no,L,big,small,y,?_⟩
  have pos : 0 < size F P.palette := Nat.add_pos_left (by decide) _
  have bound : (queries F a).length * (size F P.palette ^ R.length * size F P.palette ^ q) ≤ m := by
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul (sum_bound (fun t => (queries F t).length) ha)
      (Nat.pow_le_pow_right pos (Nat.add_le_add_right rl q))) len
  obtain ⟨w,u⟩ := same_signature c l crit r z y bound
  obtain ⟨D,enough,mem,fixed⟩ := fixed_roots R u
  exact ⟨_,D,mem,fixed,chain_of_many c l r y q enough mem fixed⟩

theorem arbitrary {P : Problem} (bad : ¬ LimitTest.Suffices P) :
    ∃ A ∈ P.unknowns, ∀ q m, (queries (frame P.rhs) A).length ≤ m →
      volume (frame P.rhs) P.palette * size (frame P.rhs) P.palette ^ (A.arity + q) ≤ m →
      ∀ p, capacity (frame P.rhs) P.palette m ≤ p →
      ∀ d, ∀ h : 2 ≤ d, (table (frame P.rhs) P.palette m p).rows.length ≤ d →
      ∃ S : Space (frame P.rhs) P.alphabet h P.palette m p (table (frame P.rhs) P.palette m p).rows.length,
        Growth S A q := by
  obtain ⟨A,mem,all⟩ := unbounded bad
  refine ⟨A,mem,?_⟩
  intro q m b y p big d h l
  obtain ⟨S,z⟩ := all m b p big d h l
  exact ⟨S,grow l z q y⟩

end Matching.Block
