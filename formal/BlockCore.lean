import BlockCount

/-! A minimal failure of simultaneous tests. Each label in one
signature class must be distinguishable by a functional variable. -/
namespace Matching.Block

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {U Γ : Ctx} {a A : Ty}
  {n m p d : Nat} {h : 2 ≤ d} {S : Space F K h U m p n}
  {e : Env F n Γ} {v : Fin n → F.Value a} {R : List (Entry F m)}

abbrev Key (F : Frame) (m : Nat) (a : Ty) := Fin m × Query F a

def Core (S : Space F K h U m p n) (e : Env F n Γ) (a : Ty)
    (v : Fin n → F.Value a) (L : List (Key F m a)) :=
  ¬ Collects S e a v L ∧ ∀ B, B.length < L.length → Collects S e a v B

theorem core_exists (c : Context S A R e) (l : n ≤ d) (crit : Critical A a)
    (r : Admits F K e a v none) (z : AllSmall S A e a v) (no : ¬ Supported F K h e a v) :
    ∃ L, m < L.length ∧ L.length ≤ m * (queries F a).length ∧ Core S e a v L := by
  let w := fun g : Fin m => (queries F a).map fun q => (g,signatureOf F a q)
  let B := (List.finRange m).flatMap w
  have eq (u : List (Fin m)) : (u.flatMap w).length = u.length * (queries F a).length := by
    induction u with
    | nil => simp
    | cons g u ih => simp [w,Nat.succ_mul,Nat.add_comm] at ih ⊢; exact ih
  have len : B.length = m * (queries F a).length := by rw [eq,List.length_finRange]
  have bad : ¬ Collects S e a v B := by
    rintro ⟨t,ut,s⟩
    apply no
    refine ⟨t,ut,fun i => CallDemand.all (inside_column c l r i) (model_eval (local_model c i) ut) ?_⟩
    intro q hq
    exact s i q hq (List.mem_flatMap.mpr ⟨S.label i,List.mem_finRange _,
      List.mem_map.mpr ⟨q,listed hq,rfl⟩⟩)
  obtain ⟨j,b,⟨L,rfl,f⟩,g⟩ := least_list
    (P := fun j => ∃ L, L.length = j ∧ ¬ Collects S e a v L) (m := B.length) ⟨B,rfl,bad⟩
  refine ⟨L,Nat.lt_of_not_ge (fun w => f (small_lists c l crit r z L w)),
    Nat.le_trans b (Nat.le_of_eq len),f,?_⟩
  exact fun B p => Classical.byContradiction fun no => Nat.not_le_of_lt p (g _ ⟨B,rfl,no⟩)

variable {L : List (Key F m a)}

theorem essential (b : Core S e a v L) {x} (hx : x ∈ L) :
    ∃ t : Tm Γ a, Uses K t ∧
      (∀ i q, Valid F K h a q → (S.label i,signatureOf F a q) ∈ L →
        (S.label i,signatureOf F a q) ≠ x → Keeps F a (v i) (valuesAt F e t i) q) ∧
      ∃ i q, Valid F K h a q ∧ (S.label i,signatureOf F a q) = x ∧
        ¬ Keeps F a (v i) (valuesAt F e t i) q := by
  classical
  have lt : (L.erase x).length < L.length := by
    rw [List.length_erase_of_mem hx]
    have := List.length_pos_of_mem hx
    omega
  obtain ⟨t,u,w⟩ := b.2 _ lt
  have ok := fun i q g p ne => w i q g ((List.mem_erase_of_ne ne).mpr p)
  refine ⟨t,u,ok,?_⟩
  apply Classical.byContradiction
  intro none
  refine b.1 ⟨t,u,?_⟩
  intro i q g p
  by_cases ex : (S.label i,signatureOf F a q) = x
  · exact Classical.byContradiction fun f => none ⟨i,q,g,ex,f⟩
  exact ok i q g p ex

def Agree (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (x y : F.Value a) :=
  Below F K h a x y ∧ Below F K h a y x

theorem different {x y : F.Value a} (u : Inside F K h a x) (w : Inside F K h a y)
    (p : ¬ Agree F K h a x y) :
    ∃ q, Valid F K h a q ∧ ask F a x q ≠ ask F a y q := by
  apply Classical.byContradiction
  intro no
  have eq : ∀ q, Valid F K h a q → ask F a x q = ask F a y q :=
    fun q v => Classical.byContradiction fun ne => no ⟨q,v,ne⟩
  exact p ⟨CallDemand.all u w (fun q g _ y => (eq q g).symm.trans y),
    CallDemand.all w u (fun q g _ y => (eq q g).trans y)⟩

theorem distinguish (c : Context S A R e) (l : n ≤ d) (r : Admits F K e a v none)
    (b : Core S e a v L) {g j : Fin m} {s : Query F a}
    (x : (g,s) ∈ L) (y : (j,s) ∈ L) (ne : g ≠ j)
    (fixed : ∀ w ∈ R, w.1 ∈ U → w.2 g = w.2 j) :
    ∃ t ∈ U, Deep A t ∧ Arrow t ∧ ∃ w : Var Γ t, ∃ f : Fin m → F.Value t,
      (∀ i, e i w = f (S.label i)) ∧ (∀ k, Inside F K h t (f k)) ∧ ¬ Agree F K h t (f g) (f j) := by
  obtain ⟨z,uz,k,i,q,valid,eq,fail⟩ := essential b x
  obtain ⟨ig,qs⟩ := Prod.mk.inj eq
  obtain ⟨u,uj,sel⟩ := S.move i j
  apply Classical.byContradiction
  intro same
  have agrees : ∀ {t} (w : Var Γ t), Agree F K h t (e i w) (e u w) := by
    intro t w
    rcases c.2 w with ⟨a,p⟩ | ⟨f,⟨arr,_,inside,deep⟩,p⟩
    · rw [p i,p u,sel]
      exact ⟨reflexive (S.valid _ _ _).1,reflexive (S.valid _ _ _).1⟩
    · rw [p i,p u,ig,uj]
      rcases deep with d | mem
      · exact Classical.byContradiction fun no => same ⟨t,c.1 w.mem,d,arr,w,f,p,inside,no⟩
      · have same' : f g = f j := fixed _ mem (c.1 w.mem)
        rw [same']
        exact ⟨reflexive (inside _),reflexive (inside _)⟩
  have dv : Below F K h a (v i) (v u) := by
    apply compare_rows (w := grid F l e) (q := true) (v := v) (r d l) i u
    rintro _ _ ⟨w,rfl⟩
    exact (agrees w).1
  have du := term_below z uz (e u) (e i) (h := h) (fun w => (agrees w).2)
  have ok := k u q valid (by rwa [uj,qs]) (by rw [uj]; exact fun h => ne (Prod.mk.inj h).1.symm)
  exact fail (fun c a => keep du valid c (ok c (keep dv valid c a)))

end Matching.Block
