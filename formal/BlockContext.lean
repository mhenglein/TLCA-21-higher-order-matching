import BlockBound

/-! Higher variables may depend on the block label. A bounded list
accounts for direct parameters. Other such variables must come from
odd argument depth at least three. -/
namespace Matching.Block

open Rows CallSource CallDemand

variable {F : Frame} {K : Sig} {U Γ : Ctx} {A a b : Ty} {n m p d k : Nat}
  {h : 2 ≤ d} {S : Space F K h U m p n} {R : List (Entry F m)} {e : Env F n Γ}

def Deep (A b : Ty) := ∃ t, Critical A t ∧ Domain b t

def Arrow (a : Ty) := ∃ u w, a = u ⇒ w

theorem deep_active (r : Deep A b) : Active A b := by
  obtain ⟨_,⟨_,u,y⟩,x⟩ := r
  exact .more u y x

theorem deep_order (r : Deep A b) : b.order + 3 ≤ A.order := by
  obtain ⟨_,u,y⟩ := r
  have q := critical_lower u
  have z := smaller y
  omega

def Admissible (F : Frame) (K : Sig) (h : 2 ≤ d) (A : Ty)
    (R : List (Entry F m)) (b : Ty) (x : Fin m → F.Value b) :=
  Arrow b ∧ Active A b ∧ (∀ g, Inside F K h b (x g)) ∧
    (Deep A b ∨ (⟨b,x⟩ : Entry F m) ∈ R)

def Context (S : Space F K h U m p n) (A : Ty) (R : List (Entry F m))
    (e : Env F n Γ) :=
  Γ ⊆ U ∧ ∀ {b} (v : Var Γ b),
    (∃ j : Fin p, ∀ i, e i v = S.get b j i) ∨
    ∃ x : Fin m → F.Value b, Admissible F K h A R b x ∧ ∀ i, e i v = x (S.label i)

theorem local_model (r : Context S A R e) : Model F K h e := by
  intro i b v
  change Inside F K h b (e i v)
  rcases r.2 v with ⟨j,u⟩ | ⟨x,t,u⟩
  · rw [u]; exact (S.valid _ _ _).1
  · rw [u]; exact t.2.2.1 _

theorem passive_extend (r : Context S A R e) (t : a ∈ U) (j : Fin p) :
    Context S A R (fun i => extend (S.get a j i) (e i)) := by
  refine ⟨List.cons_subset.mpr ⟨t,r.1⟩,?_⟩
  intro _ v
  cases v with
  | vz => exact .inl ⟨j,fun _ => rfl⟩
  | vs v => exact r.2 v

theorem active_extend (r : Context S A R e) (t : a ∈ U)
    {x : Fin m → F.Value a} (z : Admissible F K h A R a x) :
    Context S A R (fun i => extend (x (S.label i)) (e i)) := by
  refine ⟨List.cons_subset.mpr ⟨t,r.1⟩,?_⟩
  intro _ v
  cases v with
  | vz => exact .inr ⟨x,z,fun _ => rfl⟩
  | vs v => exact r.2 v

def Move (S : Space F K h U m p n) (ρ : Fin m → Fin m) (s : Fin n → Fin n) :=
  ∀ i, S.label (s i) = ρ (S.label i) ∧ ∀ b j, S.get b j (s i) = S.get b j i

noncomputable def select (S : Space F K h U m p n) (ρ : Fin m → Fin m) (i : Fin n) :=
  Classical.choose (S.move i (ρ (S.label i)))

theorem selected (S : Space F K h U m p n) (ρ : Fin m → Fin m) :
    Move S ρ (select S ρ) := fun i => Classical.choose_spec (S.move i _)

def shiftRoots (R : List (Entry F m)) (ρ : Fin m → Fin m) : List (Entry F m) :=
  R.map (fun w => ⟨w.1, fun g => w.2 (ρ g)⟩)

theorem reselect (r : Context S A R e) {ρ : Fin m → Fin m} {s : Fin n → Fin n}
    (w : Move S ρ s) : Context S A (shiftRoots R ρ) (pull e s) := by
  refine ⟨r.1,?_⟩
  intro b y
  rcases r.2 y with ⟨j,u⟩ | ⟨x,⟨ar,hx,m,z⟩,u⟩
  · exact .inl ⟨j,fun i => (u _).trans ((w i).2 b j)⟩
  · refine .inr ⟨fun g => x (ρ g),⟨ar,hx,fun g => m (ρ g),?_⟩,
      fun i => (u _).trans (congrArg x (w i).1)⟩
    exact z.imp_right fun p => List.mem_map.mpr ⟨_,p,rfl⟩

theorem respect_vars (r : Context S A R e) (g : Fin m) (l : n ≤ d)
    {b : Ty} (v : Var Γ b) : Lift (system S g l) b () (fun i => e i v) := by
  rcases r.2 v with ⟨j,u⟩ | ⟨x,t,u⟩
  · exact Block.congr (coordinate S g l b j) (fun i _ => (u i).symm)
  · exact Block.congr (constant (t.2.2.1 g) S g l)
      (fun i hi => by rw [u,hi])

theorem spare_position {w : World F.Base k} {v : Fin w.n → F.Value a}
    (z : Der K F.interp k w a v true) {hk : n ≤ k}
    (r : Context S A R e) (l : n ≤ d) (le : d ≤ k)
    (s : Fin n → Fin w.n) (u : Maps w (grid F hk e) s)
    (t : a ∈ U) (big : capacity F U m ≤ p) :
    ∃ j, Free S (fun i => v (s i)) j := by
  have g : Der K F.interp d (grid F l e) a (fun i => v (s i)) true :=
    downward l le (hk := hk) (e := e) (v := fun i => v (s i))
      (reindex (z := grid F hk e) z s u)
  apply available (l := l) big t
  intro y
  apply preserve (respects S y l) g () id
  intro b x hv
  obtain ⟨i,rfl⟩ := hv
  exact respect_vars r y l i

end Matching.Block
