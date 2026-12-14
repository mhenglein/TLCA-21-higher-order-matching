import RouteStable

/-! In a fixed nonleaf gap with a visible leaf, the two evaluations
share one argument value of smaller order. The two calls on that
argument can be held fixed at every comparison budget. -/
namespace Matching.Routes

open Rows CallDemand CallCode CallHead

variable {F : Frame} {K : Sig} {d n i m : Nat} {h : 2 ≤ d}
  {a b t : Ty} {q r : Query F a} {c : Code} {f g : F.Value a}
  {x y : Base F}

def Split (F : Frame) (K : Sig) (a : Ty) (f g : F.Value a) (q : Query F a) :=
  ∃ b, ∃ k : Pick b a, 2 ≤ b.order ∧ b.order < a.order ∧ b.result = a.result ∧
    Every F K a f k ∧ Every F K a g k ∧
    ∃ u v : Query F b, Admissible F K b u ∧ Admissible F K b v ∧
      slot F b u = slot F a q ∧ slot F b v = slot F a q ∧
      ask F b (get F k q) u = ask F a f q ∧ ask F b (get F k q) v = ask F a g q

theorem common (u : All F K a f) (w : All F K a g)
    (p : Admissible F K a q) (t : ask F a f q = some c) (z : ask F a g q ≠ some c)
    (e : Group.SameLeaves F K (d := 3) (by decide) a f g)
    (v : Viewed F K (d := 3) (by decide) a f) : Split F K a f g q := by
  obtain ⟨b,k,ord,lt,y,r⟩ := gap (Nat.le_refl 3) (u 3 (by decide))
    (w 3 (by decide)) (p 3 (by decide)) t z e v
  have s := rises u u p t y
  have m := rises u w p t r
  obtain ⟨q₁,d₁,n₁,h₁⟩ := s.real p
  obtain ⟨q₂,d₂,n₂,h₂⟩ := m.real p
  exact ⟨b,k,ord,lt,y.1,s,m,q₁,q₂,d₁,d₂,n₁,n₂,
    by rw [← at_slot,← at_slot,h₁,n₁],by rw [← at_slot,← at_slot,h₂,n₂]⟩

def Conflict (F : Frame) (K : Sig) (G : RootBit.Goal) (a : Ty) (f g : F.Value a) :=
  ∃ q : Query F a, ∃ c, ∃ H : F.Value (.atom a.result ⇒ G.out),
    Admissible F K a q ∧ All F K (.atom a.result ⇒ G.out) H ∧
    RootBit.Occurs G (.atom a.result) (slot F a q) c ∧
    (∀ z, RootBit.Hit F G (H z) ↔ F.read z (slot F a q) = some c) ∧
    ¬ Group.Leaf c ∧ ask F a f q = some c ∧ ask F a g q ≠ some c ∧
    (Viewed F K (d := 3) (by decide) a f → Split F K a f g q)

theorem residual {P : Problem} (bad : ¬ LimitTest.Suffices P) :
    ∃ e : Tuple P, Fixed P e ∧ ∃ a, ∃ j : Var P.unknowns a,
      ¬ Named (frame P.rhs) P.alphabet a (e j) ∧ ∃ t : Tm [] a, Uses P.alphabet t ∧
        let F := frame P.rhs
        (∀ d, ∀ h : 2 ≤ d, 3 ≤ d → Group.SameLeaves F P.alphabet h a (e j) (F.denote t)) ∧
        Conflict F P.alphabet (RootBit.target P) a (e j) (F.denote t) := by
  obtain ⟨e,r,a,j,no,t,w,x,q,c,H,l,v,y,z,s,b⟩ := Group.residual bad
  have u : All (frame P.rhs) P.alphabet a (e j) :=
    fun _ h => inside_of_universal r.1.2 h j
  exact ⟨e,r,a,j,no,t,w,x,q,c,H,fun _ h => (v _ h).1,fun _ h => (v _ h).2,
    y,z,l,s,b,common u (fun _ _ => Ceiling.denoted w) (fun _ h => (v _ h).1)
      s b (x 3 (by decide) (Nat.le_refl 3))⟩

end Matching.Routes
