import RouteBoard

/-! A single loss compatible on proper parts forces a jump when
the direct arguments are switched to constants one at a time.
All other calls in the third row may be arbitrary. -/
namespace Matching.Routes

open Rows CallDemand CallCode CallHead

variable {F : Frame} {K : Sig} {d n i m : Nat} {h : 2 ≤ d}
  {a b t : Ty} {q r : Query F a} {c : Code} {f g : F.Value a}
  {x y : Base F}

theorem third (fit : 3 ≤ d) (p : Inside F K h a f) (bad : ¬ Determined F K h a f)
    (s : Query F a) (z : ∀ {b} (k : Pick b a), b.result = a.result →
      get F k s = constant F x b) : ground F a f s = x := by
  obtain ⟨c,_,u,v,w,j,l,a',g,e,_⟩ := outside p bad
  let Q := Fork.triple u v s
  obtain ⟨b,k,t,y⟩ := from_spine
    (forced (q := Q) (i := 0) (j := 1) p fit w j l a' g e)
  exact At.fixed (q := Q) (f := f) (k := k) y 2 (z k t)

theorem endpoints (fit : 3 ≤ d) (p : Inside F K h a f) (bad : ¬ Determined F K h a f)
    (n : Nat) (x y : Base F) :
    let u := board F a.result n x y a
    ground F a f (u 0) = y ∧ ground F a f (u a.arity) = x := by
  constructor
  · apply third fit p bad
    intro b k t
    rw [entry,ite_eq_left t,ite_eq_right (Nat.not_lt_zero _)]
  · apply third fit p bad
    intro b k t
    rw [entry,ite_eq_left t,ite_eq_left (small _)]

def Jump (F : Frame) (a : Ty) (n : Nat) (x y : Base F) (c : Code) (f : F.Value a) (m : Nat) :=
  let u := board F a.result n x y a
  ask F a f (u (m+1)) = some c ∧ ask F a f (u m) ≠ some c

theorem first (P : Nat → Prop) (n : Nat) (w : P n) (z : ¬ P 0) :
    ∃ m, m < n ∧ P (m+1) ∧ ¬ P m := by
  induction n with
  | zero => exact (z w).elim
  | succ n ih =>
    by_cases q : P n
    · obtain ⟨m,l,t⟩ := ih q
      exact ⟨m,Nat.lt_succ_of_lt l,t⟩
    · exact ⟨n,Nat.lt_succ_self _,w,q⟩

structure Light (F : Frame) (K : Sig) (h : 2 ≤ d) (i n : Nat) (x y : Base F) (c : Code) : Prop where
  yes : Inside F K h (.atom i) x
  no : Inside F K h (.atom i) y
  hit : F.read x n = some c
  miss : ∀ m, F.read y m = none

theorem Light.lt (v : Light F K h i n x y c) : n < F.limit := by
  have hit := v.hit
  by_cases r : n < F.limit
  · exact r
  · simp [Frame.read,r] at hit

theorem Light.ok (v : Light F K h i n x y c) (a : Ty) (m : Nat) :
    Valid F K h a (board F i n x y a m) ∧ slot F a (board F i n x y a m) = n :=
  ready v.yes v.no v.lt _ _

theorem jump (fit : 3 ≤ d) (p : Inside F K h a f) (bad : ¬ Determined F K h a f)
    (v : Light F K h a.result n x y c) : ∃ m, m < a.arity ∧ Jump F a n x y c f m := by
  let u := board F a.result n x y a
  obtain ⟨r,t⟩ := endpoints fit p bad n x y
  apply first (fun m => ask F a f (u m) = some c)
  · change ask F a f (board _ _ _ _ _ _ _) = _
    rw [← at_slot,t,(v.ok _ _).2]
    exact v.hit
  · change ask F a f (board _ _ _ _ _ _ _) ≠ _
    rw [← at_slot,r,(v.ok _ _).2,v.miss]
    simp

theorem exposed (p : Inside F K h a f) (bad : ¬ Determined F K h a f) :
    ∃ n x y c, Light F K h a.result n x y c := by
  obtain ⟨c,_,q,_,w,_,_,_,e,_⟩ := outside p bad
  obtain ⟨y,t,g⟩ := blank F K h a.result
  exact ⟨_,_,_,_,inside_result p q w,t,(at_slot f q).trans e,g⟩

end Matching.Routes
