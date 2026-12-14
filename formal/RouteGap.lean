import RouteShared

/-! If a leaf is ever observed alongside a different, structured
answer, every inside replacement matching all leaves has the same
head. A mismatch then involves a functional argument. -/
namespace Matching.Routes

open Rows CallDemand CallCode CallHead

variable {F : Frame} {K : Sig} {d n i m : Nat} {h : 2 ≤ d}
  {a b t : Ty} {q r : Query F a} {c : Code} {f g : F.Value a}
  {x y : Base F}

theorem retime (s : n < F.limit) (v : Valid F K h a q) :
    ∃ r : Query F a, Valid F K h a r ∧ slot F a r = n ∧
      ∀ f, ground F a f r = ground F a f q := by
  induction a with
  | atom i => exact ⟨n,s,rfl,fun _ => rfl⟩
  | arr b a _ ih =>
    obtain ⟨u,w,e,y⟩ := ih v.2
    exact ⟨(q.1,u),⟨v.1,w⟩,e,fun _ => y _⟩

theorem show_light (p : Inside F K h a f) (u : Valid F K h a q) (t : ask F a f q = some c) :
    ∃ y, Light F K h a.result (slot F a q) (ground F a f q) y c := by
  obtain ⟨y,s,z⟩ := blank F K h a.result
  exact ⟨_,inside_result p q u,s,(at_slot f q).trans t,z⟩

theorem leaf_short (l : Group.Leaf c) : c.parts.length = 1 := by
  cases c with
  | var | con => rfl
  | app a f t =>
    have q := l f (List.mem_cons_of_mem _ (List.mem_append_left _ f.held))
    have e := congrArg (fun z => z.parts.length) q
    simp only [Code.parts,List.length_cons,List.length_append] at e
    omega
  | lam t =>
    have q := l t (List.mem_cons_of_mem _ t.held)
    have e := congrArg (fun z => z.parts.length) q
    simp [Code.parts] at e

theorem short_leaf (s : c.parts.length = 1) : Group.Leaf c := by
  intro t w
  by_cases z : t = c
  · exact z
  · have q := short w z
    have p : t.parts.length ≠ 0 := by cases t <;> simp [Code.parts]
    omega

theorem varies (p : Inside F K h a f) (w : Valid F K h a r)
    (u : Valid F K h a q) (t : ask F a f q = some c) (l : Group.Leaf c)
    {z : Code} (hit : ask F a f r = some z) (rich : ¬ Group.Leaf z) :
    ¬ Determined F K h a f := by
  intro ok
  obtain ⟨_,v⟩ := show_light p u t
  obtain ⟨s,j,e,eq⟩ := retime v.lt w
  have bit := ok c (Group.in_pool t) q s u j e.symm
    (fun _ _ _ b m ne => (ne (l b m)).elim) t
  rw [← at_slot,eq] at bit
  rw [← at_slot] at hit
  exact rich (short_leaf ((uniform (inside_result p r w) _ _ z c hit bit).trans (leaf_short l)))

def Viewed (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (f : F.Value a) :=
  ∃ q, Valid F K h a q ∧ ∃ c, Group.Leaf c ∧ ask F a f q = some c

theorem gap (fit : 3 ≤ d) (p : Inside F K h a f) (u : Inside F K h a g)
    (w : Valid F K h a r) (hit : ask F a f r = some c) (miss : ask F a g r ≠ some c)
    (s : Group.SameLeaves F K h a f g) (v : Viewed F K h a f) :
    ∃ b, ∃ k : Pick b a, 2 ≤ b.order ∧ b.order < a.order ∧
      Focus F K d a f k ∧ Focus F K d a g k := by
  obtain ⟨q,y,z,l,t⟩ := v
  obtain ⟨_,a'⟩ := show_light p y t
  have rich : ¬ Group.Leaf c := fun l => miss ((s r w c l).mp hit)
  obtain ⟨b,k,b₁⟩ := focus_outside fit p (varies p w y t l hit rich)
  have b₂ := b₁.from_leaf fit a' l u s
  obtain ⟨d,e⟩ := b₁.functional fit b₂ (q := r) (fun eq => miss (eq.symm.trans hit))
  exact ⟨_,k,d,e,b₁,b₂⟩

end Matching.Routes
