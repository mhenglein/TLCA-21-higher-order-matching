import RouteSignal

/-! Hold two rows for the switch. On the remaining rows we obtain
a common path starting at the switched position. Its arguments are
derived on the remaining grid. -/
namespace Matching.Routes

open Rows CallDemand CallCode CallHead

variable {F : Frame} {K : Sig} {d n i m : Nat} {h : 2 ≤ d}
  {a b t : Ty} {q r : Query F a} {c : Code} {f g : F.Value a}
  {x y : Base F}

theorem index {N : Nat} {l : N ≤ d} {Q : Fin N → Query F a}
    {k : Pick b a} {j : Fin N}
    (v : Light F K h a.result n x y c) (p : At F K l a Q f k)
    (s : b.result = a.result) (e : Q j = board F a.result n x y a m) :
    ask F a f (Q j) = some c ↔ number k < m := by
  have w : get F k (Q j) = constant F (if number k < m then x else y) b := by
    rw [e,entry,ite_eq_left s]
  rw [← at_slot,p.fixed j w,e,(v.ok _ _).2]
  split
  · next g => exact iff_of_true v.hit g
  · next g => exact iff_of_false (by rw [v.miss]; simp) g

theorem pointed (p : Inside F K h a f) (v : Light F K h a.result n x y c)
    (u : Jump F a n x y c f m) {N : Nat} (limit : N ≤ d)
    (Q : Fin N → Query F a) (j l : Fin N)
    (s : Q j = board F a.result n x y a (m+1)) (t : Q l = board F a.result n x y a m) :
    ∃ b, ∃ k : Pick b a, b.result = a.result ∧ number k = m ∧ At F K limit a Q f k := by
  have left := v.ok a (m+1)
  have right := v.ok a m
  have hit : ask F a f (Q j) = some c := s.symm ▸ u.1
  have miss : ask F a f (Q l) ≠ some c := t.symm ▸ u.2
  have e := forced p limit (s.symm ▸ left.1 : Valid F K h a (Q j))
    (t.symm ▸ right.1 : Valid F K h a (Q l))
    (by rw [s,t,left.2,right.2]) (by rw [s,t]; exact linked v.yes v.hit v.miss a _ _) hit miss
  obtain ⟨b,k,z,r⟩ := from_spine e
  have w : At F K limit a Q f k := r
  have l₁ := (index v w z s).mp hit
  have l₂ : ¬ number k < m := fun e => miss ((index v w z t).mpr e)
  exact ⟨b,k,z,by omega,w⟩

def Focus (F : Frame) (K : Sig) (d : Nat) (a : Ty) (f : F.Value a) (k : Pick b a) :=
  b.result = a.result ∧ ∀ {N} (l : N ≤ d), N+2 ≤ d →
    ∀ Q : Fin N → Query F a, At F K l a Q f k

theorem focus_jump (fit : 3 ≤ d) (p : Inside F K h a f) (v : Light F K h a.result n x y c)
    (u : Jump F a n x y c f m) :
    ∃ b, ∃ k : Pick b a, number k = m ∧ Focus F K d a f k := by
  let a₁ := board F a.result n x y a (m+1)
  let a₂ := board F a.result n x y a m
  obtain ⟨b,k,w,z,_⟩ := pointed p v u fit (Fork.triple a₁ a₂ a₂) 0 1 rfl rfl
  refine ⟨b,k,z,w,?_⟩
  intro N l limit Q
  let R : Fin (N+2) → Query F a := Fin.cases a₁ (Fin.cases a₂ Q)
  obtain ⟨j,t,_,y,r⟩ := pointed p v u limit R ⟨0,by omega⟩ ⟨1,by omega⟩ rfl rfl
  have eq := unique t k (y.trans z.symm)
  cases eq
  let s := fun i : Fin N => i.succ.succ
  have u' := Path.restrict r (shrink (l' := l) s)
  have e : (fun i => R (s i)) = Q := by
    funext i
    simp [R,s]
  change At F K l a (fun i => R (s i)) f _ at u'
  rwa [e] at u'

theorem focus_outside (fit : 3 ≤ d) (p : Inside F K h a f)
    (bad : ¬ Determined F K h a f) :
    ∃ b, ∃ k : Pick b a, Focus F K d a f k := by
  obtain ⟨_,_,_,_,v⟩ := exposed p bad
  obtain ⟨_,_,u⟩ := jump fit p bad v
  obtain ⟨b,k,_,r⟩ := focus_jump fit p v u
  exact ⟨b,k,r⟩

end Matching.Routes
