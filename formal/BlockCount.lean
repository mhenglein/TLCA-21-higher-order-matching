import BlockPacket

/-! The obstruction needs many genuinely different assignments to
functional variables. The passive coordinates never enter the count. -/
namespace Matching.Block

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {U Γ : Ctx} {a A : Ty}
  {n m p d : Nat} {h : 2 ≤ d} {S : Space F K h U m p n}
  {e : Env F n Γ} {v : Fin n → F.Value a} {R : List (Entry F m)}

def RowsCover (S : Space F K h U m p n) (e : Env F n Γ) (L : List (Fin m)) :=
  ∀ i, ∃ j, S.label j ∈ L ∧ SameRow e i j

theorem inside_column (c : Context S A R e) (l : n ≤ d)
    (r : Admits F K e a v none) (i : Fin n) : Inside F K h a (v i) := by
  apply at_row (w := grid F l e) (v := v) (q := true) (r _ l) i
  rintro _ _ ⟨y,rfl⟩
  exact local_model c i y

theorem rows_needed (c : Context S A R e) (l : n ≤ d) (crit : Critical A a)
    (r : Admits F K e a v none) (z : AllSmall S A e a v) (no : ¬ Supported F K h e a v)
    {L : List (Fin m)} (hit : RowsCover S e L) :
    m < L.length * (queries F a).length := by
  let w := fun g : Fin m => (queries F a).map fun q => (g,signatureOf F a q)
  have eq (u : List (Fin m)) : (u.flatMap w).length = u.length * (queries F a).length := by
    induction u with
    | nil => simp
    | cons g u ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      simp [w]
  apply Nat.lt_of_not_ge
  intro b
  obtain ⟨t,ut,ok⟩ := small_lists c l crit r z (L.flatMap w) (by rw [eq]; exact b)
  apply no
  refine ⟨t,ut,?_⟩
  intro i
  apply CallDemand.all (inside_column c l r i) (model_eval (local_model c i) ut)
  intro q valid
  obtain ⟨j,hj,s⟩ := hit i
  exact see_copy (local_model c) l r s t q valid (ok j q valid
    (List.mem_flatMap.mpr ⟨S.label j,hj,List.mem_map.mpr ⟨q,listed valid,rfl⟩⟩))

theorem nonpassive (c : Context S A R e) (l : n ≤ d)
    (r : Admits F K e a v none) (z : AllSmall S A e a v) (no : ¬ Supported F K h e a v) :
    ∃ b, Domain b a ∧ Arrow b ∧ ∃ x, Inside F K h b x ∧ ¬ Passive F K h b x := by
  apply Classical.byContradiction
  intro all
  have passive {b} (y : Domain b a) {x} (g : Inside F K h b x) : Passive F K h b x := by
    cases b with
    | atom => exact passive_atom g
    | arr t u =>
      exact Classical.byContradiction fun nt => all ⟨_,y,⟨t,u,rfl⟩,x,g,nt⟩
  have one : ∀ b, (∀ {t}, Domain t b → ∀ x, Inside F K h t x → Passive F K h t x) →
      ∃ q, Pick F K h A ([] : List (Entry F m)) b q ∧
        ∀ g y, Valid F K h b y → q g y := by
    intro b
    induction b with
    | atom => exact fun _ => ⟨_,.base,fun _ _ _ => trivial⟩
    | arr t u _ ih =>
      intro j
      obtain ⟨w,uw,ok⟩ := ih (fun h => j (.later h))
      exact ⟨_,.free uw,fun g y vy => ⟨j .first _ vy.1,ok g _ vy.2⟩⟩
  obtain ⟨q,uq,ok⟩ := one a (fun y _ g => passive y g)
  obtain ⟨t,ut,y⟩ := z id q uq
  refine no ⟨t,ut,?_⟩
  intro i
  apply CallDemand.all (inside_column c l r i) (model_eval (local_model c i) ut)
  intro w u
  obtain ⟨j,_,eq⟩ := restore c id i (S.label i) rfl
  exact see_copy (local_model c) l r eq t w u (y j w u (ok _ w u))

end Matching.Block
