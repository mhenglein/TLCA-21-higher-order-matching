import CallEscape

/-! In a shortest failing sample, replace any two requests by a
single successful request. One term now meets all remaining demands
and the replacement but misses at least one deleted demand. -/
namespace Matching.CallSource

open Rows CallDemand

variable {F : Frame} {K : Sig} {Γ : Ctx} {a : Ty} {d n j : Nat}
  {h : 2 ≤ d} {e : Env F n Γ} {v : Fin n → F.Value a}
  {s : Fin j → Fin n} {q : Fin j → Query F a} {c : Letters j}

def Hits (F : Frame) (e : Env F n Γ) (t : Tm Γ a) (i : Fin n)
    (r : Query F a) (w : Code) := ask F a (valuesAt F e t i) r = some w

theorem replace_two (least : ∀ l, Missing F K h e a v l → j ≤ l)
    (ok : ∀ i, Valid F K h a (q i) ∧ ask F a (v (s i)) (q i) = some (c i))
    (no : ¬ Serviced F K (pull e s) a q c)
    {x y : Fin j} (ne : x ≠ y) (u : Fin n) (r : Query F a) (w : Code)
    (g : Valid F K h a r) (z : ask F a (v u) r = some w) :
    ∃ t : Tm Γ a, Uses K t ∧ Hits F e t u r w ∧
      (∀ i, i ≠ x → i ≠ y → Hits F e t (s i) (q i) (c i)) ∧
      ¬ (Hits F e t (s x) (q x) (c x) ∧ Hits F e t (s y) (q y) (c y)) := by
  let l := (List.finRange j).erase x
  have lt : l.length < j := by
    have p := List.length_erase_of_mem (List.mem_finRange x)
    rw [List.length_finRange] at p
    have t := x.isLt
    unfold l
    omega
  let b := fun i => if l.get i = y then u else s (l.get i)
  let f := fun i => if l.get i = y then r else q (l.get i)
  let d' := fun i => if l.get i = y then w else c (l.get i)
  have meets : Serviced F K (pull e b) a f d' := by
    apply Classical.byContradiction
    intro p
    refine Nat.not_le_of_lt lt (least l.length ⟨b,f,d',?_,p⟩)
    intro i
    by_cases e' : l.get i = y
    · simpa only [b,f,d',ite_eq_left e'] using And.intro g z
    · simpa only [b,f,d',ite_eq_right e'] using ok (l.get i)
  obtain ⟨t,ut,hit⟩ := meets
  have get (i : Fin j) (p : i ≠ x) :
      Hits F e t (if i = y then u else s i) (if i = y then r else q i)
        (if i = y then w else c i) := by
    obtain ⟨k,ek⟩ := List.mem_iff_get.mp
      (show i ∈ l from (List.mem_erase_of_ne p).mpr (List.mem_finRange _))
    have v : Hits F e t (b k) (f k) (d' k) := hit k
    simpa only [b,f,d',ek] using v
  have rest (i : Fin j) (p : i ≠ x) (l : i ≠ y) : Hits F e t (s i) (q i) (c i) := by
    simpa only [ite_eq_right l] using get i p
  refine ⟨t,ut,by simpa using get y ne.symm,rest,?_⟩
  intro both
  refine no ⟨t,ut,?_⟩
  intro i
  by_cases p : i = x
  · subst i; exact both.1
  by_cases z : i = y
  · subst i; exact both.2
  exact rest i p z

def Lower (F : Frame) (K : Sig) (h : 2 ≤ d) :
    (a : Ty) → Query F a → Query F a → Prop
  | .atom _, p, q => p = q
  | .arr a b, p, q => Below F K h a p.1 q.1 ∧ Lower F K h b p.2 q.2

theorem propagate {p q : Query F a} (l : Lower F K h a p q) {x : F.Value a}
    (g : Inside F K h a x) (vq : Valid F K h a q) : Positive.Extends (ask F a x p) (ask F a x q) := by
  induction a with
  | atom =>
    change p = q at l
    subst q
    exact fun _ z => z
  | arr a b _ ih =>
    have z := (reflexive g).2.2 _ _ l.1
    intro w e
    have inside := (sides z).1
    exact keep z vq.2 _ (ih l.2 inside vq.2 w e)

def Separate (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty)
    (u : F.Value a) (p q : Query F a) :=
  ¬ ∃ r, Valid F K h a r ∧ Lower F K h a r p ∧ Lower F K h a r q ∧
      ∃ w, ask F a u r = some w

theorem split_pair {H : Columns F n} (bad : Failure F K h H e a v)
    (least : ∀ l, Missing F K h e a v l → j ≤ l)
    (ok : ∀ i, Valid F K h a (q i) ∧ ask F a (v (s i)) (q i) = some (c i))
    (no : ¬ Serviced F K (pull e s) a q c)
    {x y : Fin j} (ne : x ≠ y) (eq : s x = s y) :
    Separate F K h a (v (s x)) (q x) (q y) := by
  rintro ⟨r,g,l,m,w,z⟩
  obtain ⟨t,u,k,_,f⟩ := replace_two least ok no ne (s x) r w g z
  have both (i : Fin j) (p : s i = s x) (low : Lower F K h a r (q i)) :
      Hits F e t (s i) (q i) (c i) := by
    have a' := (ok i).2
    rw [p] at a' ⊢
    have old := propagate low (in_model bad (s x)) (ok i).1 w z
    have new := propagate low (model_eval (bad.1 (s x)) u) (ok i).1 w k
    exact new.trans (old.symm.trans a')
  exact f ⟨both x rfl l,both y eq.symm m⟩

theorem repeated {H : Columns F n} (bad : Failure F K h H e a v) (big : n < j)
    (least : ∀ l, Missing F K h e a v l → j ≤ l)
    (ok : ∀ i, Valid F K h a (q i) ∧ ask F a (v (s i)) (q i) = some (c i))
    (no : ¬ Serviced F K (pull e s) a q c) :
    ∃ x y, x ≠ y ∧ s x = s y ∧ Separate F K h a (v (s x)) (q x) (q y) := by
  obtain ⟨x,y,ne,eq⟩ := Samples.collide (List.finRange j)
    (Table.ofList (List.finRange n) List.mem_finRange) s (List.nodup_finRange _)
      (by simpa [Table.ofList] using big)
  exact ⟨x,y,ne,eq,split_pair bad least ok no ne eq⟩

end Matching.CallSource
