import CallHead

/-! A fixed argument position for every valid call, with a common
transformation of the calls preserving every closed family of tests. -/
namespace Matching.CallHead

open Rows CallDemand CallCode

variable {F : Frame} {K : Sig} {d n : Nat} {h : 2 ≤ d} {l : n ≤ d}
  {a b t : Ty} {D : Closed} {q : Fin n → Query F a}

theorem cons {x y : F.Value t} {u v : Query F b}
    (w : CallCode.Rel D F K h t x y) (z : Linked D F K h b u v) :
    Linked D F K h (t ⇒ b) (x,u) (y,v) := by
  intro s f g e
  cases e with
  | first => exact w
  | next m => exact z m

theorem follow {x : Fin n → F.Value t} (p : Spine F K l a q t x) (h : 2 ≤ d) :
    ∃ b, ∃ k : Pick b a, b.result = t.result ∧ ∃ u : Fin n → Query F t → Query F b,
      (∀ i r, slot F b (u i r) = slot F t r) ∧
      (∀ i r, ask F b (get F k (q i)) (u i r) = ask F t (x i) r) ∧
      (∀ i, Valid F K h a (q i) → ∀ r, Valid F K h t r → Valid F K h b (u i r)) ∧
      (∀ D i j, Linked D F K h a (q i) (q j) → ∀ r s, Linked D F K h t r s →
        Linked D F K h b (u i r) (u j s)) := by
  induction p with
  | head k =>
    exact ⟨_,k,rfl,fun _ r => r,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ z => z,
      fun _ _ _ _ _ _ z => z⟩
  | @app t b f x _ z ih =>
    obtain ⟨w,k,r,u,sl,e,v,g⟩ := ih
    refine ⟨w,k,r,fun i s => u i (x i,s),fun i s => sl i _,fun i s => e i _,
      fun i ok s vs => v i ok _ ⟨valid_row z ok,vs⟩,?_⟩
    intro D i j m r s y
    exact g D i j m _ _ (cons (along z i j (links m)) y)

theorem in_domain (k : Pick b a) : CallSource.Domain b a := by
  induction k with
  | first => exact .first
  | next _ ih => exact .later ih

def Route (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (f : F.Value a)
    (b : Ty) (k : Pick b a) (u : Query F a → Query F b) :=
  b.result = a.result ∧
    (∀ r, Valid F K h a r → Valid F K h b (u r) ∧ slot F b (u r) = slot F a r ∧
      ask F b (get F k r) (u r) = ask F a f r) ∧
    (∀ D r s, Valid F K h a r → Valid F K h a s → Linked D F K h a r s →
      Linked D F K h b (u r) (u s))

theorem route {f : F.Value a} (p : Inside F K h a f) (bad : ¬ Determined F K h a f)
    (fit : (queries F a).length ≤ d) :
    ∃ b, b.order < a.order ∧ ∃ k : Pick b a, ∃ u, Route F K h a f b k u := by
  classical
  obtain ⟨b,k,r,u,sl,e,v,g⟩ := follow (table p bad fit) h
  let take := fun z (w : Valid F K h a z) => Classical.choose (List.mem_iff_get.mp (listed w))
  have eq : ∀ z (w : Valid F K h a z), (queries F a).get (take z w) = z :=
    fun z w => Classical.choose_spec (List.mem_iff_get.mp (listed w))
  let go : Query F a → Query F b := fun z =>
    if w : Valid F K h a z then u (take z w) (slot F a z) else start F b 0
  refine ⟨_,CallSource.smaller (in_domain k),k,go,r,?_,?_⟩
  · intro z w
    simp only [go,dite_eq_left w]
    have vz : slot F a z < F.limit := by
      clear p bad fit k r u sl e v g take eq go f
      induction a with
      | atom => exact w
      | arr _ _ _ ih => exact ih _ w.2
    refine ⟨v (take z w) (by rw [eq z w]; exact w) _ vz,sl _ _,?_⟩
    have y := e (take z w) (slot F a z)
    rw [eq z w] at y
    exact y.trans (at_slot f z)
  · intro D z y w m c
    simp only [go,dite_eq_left w,dite_eq_left m]
    apply g
    · rw [eq z w,eq y m]
      exact c
    · intro _ _ _ l
      cases l

/-- The final ground tail has no direct inputs. The *conclusion*
compares the actual inputs supplied to the selected head, at type b. -/
theorem transport {k : Pick b a} {f : F.Value a} {u : Query F a → Query F b}
    (p : Route F K h a f b k u) {r s : Query F a}
    (v : Valid F K h a r) (w : Valid F K h a s)
    (e : Preserves D F K h a r s) : Preserves D F K h b (u r) (u s) := by
  intro t x y pair z vz
  exact observations (p.2.2 D r s v w (linked v w e) pair) vz

end Matching.CallHead
