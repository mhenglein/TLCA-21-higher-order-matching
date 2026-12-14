import CallChild

/-! Expand a failure on an arbitrary grid to a smallest simultaneous
set of successful demands. The term in the definition of Supported
must work on the whole grid, not on each row separately. -/
namespace Matching.CallSource

open Rows CallDemand

variable {F : Frame} {K : Sig} {Γ : Ctx} {a : Ty} {d n m : Nat} {h : 2 ≤ d}
  {e : Env F n Γ} {H : Columns F n} {v : Fin n → F.Value a}

def pull (e : Env F n Γ) (s : Fin m → Fin n) : Env F m Γ := fun i => e (s i)

def lifted (F : Frame) (H : Columns F n) (s : Fin m → Fin n)
    (a : Ty) (q : Fin m → Query F a) : Columns F m :=
  fun b y => (∃ x, H b x ∧ y = fun i => x (s i)) ∨ inputs F a q b y

theorem lift_ready (r : Ready F H e) (s : Fin m → Fin n) (q : Fin m → Query F a) :
    Ready F (lifted F H s a q) (pull e s) := by
  intro b x
  rcases r x with u | ⟨f,g⟩
  · exact .inl (.inl ⟨_,u,rfl⟩)
  · exact .inr ⟨fun i => f (s i),fun i => g (s i)⟩

theorem lifted_der (r : Admits F K e a v none) (s : Fin m → Fin n) :
    Admits F K (pull e s) a (fun i => v (s i)) none := by
  intro k hk
  have le := Nat.le_max_left n k
  have d := r (max n k) le
  exact downward hk (Nat.le_max_right n k) (e := pull e s) (v := fun i => v (s i))
      (hk := Nat.le_trans hk (Nat.le_max_right n k))
      (reindex (z := grid F (Nat.le_trans hk (Nat.le_max_right n k)) (pull e s)) d s
        (by rintro b y ⟨j,rfl⟩; exact ⟨j,rfl⟩))

theorem in_model (r : Failure F K h H e a v) (i : Fin n) : Inside F K h a (v i) := by
  have g := Nat.le_max_left n d
  apply inside_at (w := grid F g e) (q := true) (v := v)
    (Nat.le_max_right n d) (r.2.2.1 _ g) i
  rintro _ _ ⟨j,rfl⟩
  exact r.1 i j

def Missing (F : Frame) (K : Sig) (h : 2 ≤ d) (e : Env F n Γ) (a : Ty)
    (v : Fin n → F.Value a) (m : Nat) :=
  ∃ s : Fin m → Fin n, ∃ q : Fin m → Query F a, ∃ c : Letters m,
    (∀ i, Valid F K h a (q i) ∧ ask F a (v (s i)) (q i) = some (c i)) ∧
    ¬ Serviced F K (pull e s) a q c

theorem missing (z : Failure F K h H e a v) :
    ∃ m ≤ n * (queries F a).length, Missing F K h e a v m := by
  classical
  let w := (List.finRange n).flatMap fun i => (queries F a).map fun q => (i,q)
  have len : w.length = n * (queries F a).length := by
    have aux (l : List (Fin n)) : (l.flatMap fun i => (queries F a).map fun q => (i,q)).length
        = l.length * (queries F a).length := by
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
    simpa [w] using aux (List.finRange n)
  let test := fun t : Fin n × Query F a =>
    Valid F K h a t.2 ∧ ∃ u, ask F a (v t.1) t.2 = some u
  let l := w.filter fun t => decide (test t)
  have mem (t) : t ∈ l ↔ test t := by
    constructor
    · exact fun g => of_decide_eq_true (List.mem_filter.mp g).2
    · intro y
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨t.1,List.mem_finRange _,
        List.mem_map.mpr ⟨t.2,listed y.1,rfl⟩⟩,decide_eq_true y⟩
  have ok (i : Fin l.length) : test (l.get i) := (mem _).mp (List.get_mem _ _)
  let c := fun i => Classical.choose (ok i).2
  refine ⟨l.length,len ▸ List.length_filter_le _ _,fun i => (l.get i).1,
    fun i => (l.get i).2,c,fun i => ⟨(ok i).1,Classical.choose_spec (ok i).2⟩,?_⟩
  rintro ⟨t,u,g⟩
  apply z.2.2.2
  refine ⟨t,u,fun i => CallDemand.all (in_model z i) (model_eval (z.1 i) u) ?_⟩
  intro q vq b eq
  obtain ⟨j,ej⟩ := List.mem_iff_get.mp ((mem (i,q)).mpr ⟨vq,b,eq⟩)
  have one := g j
  change ask F a (eval F.interp (e (l.get j).1) t) (l.get j).2 = some (c j) at one
  have two : ask F a (v (l.get j).1) (l.get j).2 = some (c j) :=
    Classical.choose_spec (ok j).2
  rw [ej] at one two
  exact one.trans (two.symm.trans eq)

theorem least_list {P : Nat → Prop} (w : P m) :
    ∃ l ≤ m, P l ∧ ∀ j, P j → l ≤ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases p : ∃ j, j < m ∧ P j
    · obtain ⟨j,hj,g⟩ := p
      obtain ⟨l,b,z⟩ := ih j hj g
      exact ⟨l,Nat.le_trans b (Nat.le_of_lt hj),z⟩
    · exact ⟨m,Nat.le_refl _,w,fun j z => Nat.le_of_not_lt fun le => p ⟨j,le,z⟩⟩

theorem shortest (z : Failure F K h H e a v) :
    ∃ m ≤ n * (queries F a).length, 0 < m ∧ Missing F K h e a v m ∧
      ∀ j, Missing F K h e a v j → m ≤ j := by
  obtain ⟨l,le,w⟩ := missing z
  obtain ⟨j,b,jm,r⟩ := least_list w
  refine ⟨j,Nat.le_trans b le,?_,jm,r⟩
  cases j with
  | zero =>
    obtain ⟨s,q,c,_,no⟩ := jm
    exact (no ⟨_,allowed_spare _ _ _,fun i => Fin.elim0 i⟩).elim
  | succ => exact Nat.succ_pos _

end Matching.CallSource
