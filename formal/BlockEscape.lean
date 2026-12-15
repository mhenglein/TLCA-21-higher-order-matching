import BlockRecover

/-! A missed negative instance would force simultaneous failure
even when every one of the short tests ranges over all passive inputs,
all slots and all passive coordinates of the surrounding context. -/
namespace Matching.Block

open Rows CallDemand CallSource

variable {P : Problem} {F : Frame} {K : Sig} {U Γ : Ctx} {A a : Ty}
  {n m p d k : Nat} {h : 2 ≤ d} {S : Space F P.alphabet h P.palette m p n}
  {v : Tuple P}

theorem pick_more {r : Tests F m a} {R L : List (Entry F m)}
    (u : Pick F K h A R a r) (e : R ⊆ L) : Pick F K h A L a r := by
  induction u with
  | base => exact .base
  | free _ ih => exact .free ih
  | given v _ ih =>
    obtain ⟨a,b,c,w⟩ := v
    exact .given ⟨a,b,c,w.imp_right (fun z => e z)⟩ ih

theorem cover (K : Sig) (h : 2 ≤ d) (u : Eligible A a) (q : Fin m → Query F a) :
    ∃ R : List (Entry F m), R.length ≤ a.arity ∧
      ∃ r, Pick F K h A R a r ∧ ∀ g, Valid F K h a (q g) → r g (q g) := by
  classical
  induction a with
  | atom => exact ⟨[],Nat.le_refl _,_,.base,fun _ _ => trivial⟩
  | arr a b _ ih =>
    obtain ⟨R,l,r,test,s⟩ := ih (fun j => u (.later j)) (fun i => (q i).2)
    cases a with
    | atom i =>
      exact ⟨R,Nat.le_succ_of_le l,_,.free test,
        fun g e => ⟨passive_atom e.1,s g e.2⟩⟩
    | arr t y =>
      let x := fun g => if Inside F K h (t ⇒ y) (q g).1 then (q g).1 else
        (F.view (t ⇒ y)).up (fun _ => some (.var 0))
      let L : List (Entry F m) := ⟨_,x⟩ :: R
      have z : Admissible F K h A L (t ⇒ y) x := by
        refine ⟨⟨_,_,rfl⟩,u .first,?_,.inr List.mem_cons_self⟩
        intro g
        unfold x
        split
        · assumption
        · exact probe _ _ _ _ _
      refine ⟨L,Nat.succ_le_succ l,_,.given z (pick_more test (List.subset_cons_of_subset _ (List.Subset.refl _))),?_⟩
      intro g e
      exact ⟨(ite_eq_left e.1).symm,s g e.2⟩

theorem list_all (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty)
    (b : (queries F a).length ≤ m) :
    ∃ q : Fin m → Query F a, ∀ r, Valid F K h a r → ∃ g, q g = r := by
  let w := queries F a
  refine ⟨fun i => if z : i.val < w.length then w.get ⟨i.val,z⟩ else start F a 0,?_⟩
  intro r e
  obtain ⟨j,p⟩ := List.mem_iff_get.mp (listed e)
  exact ⟨⟨j.val,Nat.lt_of_lt_of_le j.isLt b⟩,by simpa only [w,dite_eq_left j.isLt] using p⟩

theorem no_cover (f : Fixed P v) (i : Var P.unknowns A)
    (miss : ¬ Named (frame P.rhs) P.alphabet A (v i))
    {S : Space (frame P.rhs) P.alphabet h P.palette m p n}
    (len : (queries (frame P.rhs) A).length ≤ m)
    (big : capacity (frame P.rhs) P.palette m ≤ p)
    (l : n ≤ d) (le : d ≤ k) :
    ¬ Enough S A (Nat.le_trans l le) := by
  intro samp
  let F := frame P.rhs
  obtain ⟨q,w⟩ := list_all F P.alphabet h A len
  obtain ⟨R,b,r,test,s⟩ := cover P.alphabet h (A := A) (fun t => .first t) q
  have hk := Nat.le_trans l le
  have hk' : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans h le)
  have ctx : Context S A R (CallSource.initial F n) :=
    ⟨List.nil_subset _,by intro _ y; cases y⟩
  have t := (LimitTest.universal_iff v).mp f.1.2 k hk' i
  have y : A ∈ P.palette := List.mem_flatMap.mpr ⟨A,List.mem_append_left _ i.mem,A.mem_pieces⟩
  have ans : Answers S A R (CallSource.initial F n) A (fun _ => v i) :=
    (Block.recover l le big samp t (fun _ => (0 : Fin 1)) ctx b
      (fun {_ _} p => False.elim p) y).2
  obtain ⟨z,uz,yes⟩ := ans r test
  apply miss
  apply locked f (full f.1.2 f.1.1 h) i (v := F.denote z) ⟨z,uz,rfl⟩
  intro q' _ valid
  obtain ⟨g,rfl⟩ := w q' valid
  obtain ⟨x,eq⟩ := S.onto g
  exact yes x _ valid (by rw [eq]; exact s g valid)

def Obstruction (S : Space F P.alphabet h P.palette m p n) (A : Ty) :=
  ∃ (Γ : Ctx) (e : Env F n Γ) (R : List (Entry F m)),
    R.length ≤ A.arity ∧ Context S A R e ∧
    ∃ t ∈ P.palette, Critical A t ∧ ∃ x : Fin n → F.Value t,
      Admits F P.alphabet e t x none ∧ AllSmall S A e t x ∧
        ¬ Supported F P.alphabet h e t x

theorem force (f : Fixed P v) (i : Var P.unknowns A)
    (miss : ¬ Named (frame P.rhs) P.alphabet A (v i))
    (S : Space (frame P.rhs) P.alphabet h P.palette m p n)
    (len : (queries (frame P.rhs) A).length ≤ m)
    (big : capacity (frame P.rhs) P.palette m ≤ p) (l : n ≤ d) :
    Obstruction S A := by
  obtain ⟨k,le,w⟩ := uniform (frame P.rhs) P.alphabet P.palette d
  apply Classical.byContradiction
  intro no
  apply no_cover f i miss (S := S) len big l le
  intro Γ e R rl z t ht c x y u
  apply Classical.byContradiction
  intro neg
  exact no ⟨Γ,e,R,rl,z,t,ht,c,x,w n l e z.1 _ t ht x y,u,neg⟩

theorem unbounded (bad : ¬ LimitTest.Suffices P) :
    ∃ A ∈ P.unknowns, ∀ m, (queries (frame P.rhs) A).length ≤ m →
      ∀ p, capacity (frame P.rhs) P.palette m ≤ p →
      ∀ d, ∀ h : 2 ≤ d, (table (frame P.rhs) P.palette m p).rows.length ≤ d →
      ∃ S : Space (frame P.rhs) P.alphabet h P.palette m p (table (frame P.rhs) P.palette m p).rows.length,
        Obstruction S A := by
  obtain ⟨e,f,⟨A,i,no⟩,_⟩ := obstruction bad
  refine ⟨A,i.mem,?_⟩
  intro m len p big d h l
  obtain ⟨s⟩ := exists_space (frame P.rhs) P.alphabet h P.palette m p
  exact ⟨s,force f i no s len big l⟩

end Matching.Block
