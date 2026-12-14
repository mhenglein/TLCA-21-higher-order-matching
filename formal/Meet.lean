import ForkLoss
import StarTest

/-! Intersection of successes. The first value must keep every
selected bit common to the last two. Arrows test related triples of
inside inputs. The last two can have unrelated failures. -/
namespace Matching.Meet

open Rows CallDemand CallCode

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d}
  {a b : Ty} {D : Closed}

def Holds (D : Closed) (i n : Nat) (s t u : Option Code) :=
  ∀ c, D.test i n c → t = some c → u = some c → s = some c

theorem combine (D : Closed) (a : Ty) {i n : Nat} {s t u x y z : Option Code}
    (p : Holds D i n s t u) (q : Holds D a.result n x y z) :
    Holds D i n (Frame.combine a s x) (Frame.combine a t y) (Frame.combine a u z) := by
  intro c w et eu
  cases t <;> cases y <;> cases et
  cases u <;> cases z <;> cases eu
  rw [p _ (D.parts w).1 rfl rfl,q _ (D.parts w).2 rfl rfl]
  rfl

def Inside3 (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (x y z : F.Value a) :=
  Inside F K h a x ∧ Inside F K h a y ∧ Inside F K h a z

def Rel (D : Closed) (F : Frame) (K : Sig) (h : 2 ≤ d) :
    (a : Ty) → F.Value a → F.Value a → F.Value a → Prop
  | .atom i, x, y, z => Inside3 F K h (.atom i) x y z ∧
    ∀ n, Holds D i n (F.read x n) (F.read y n) (F.read z n)
  | .arr a b, f, g, k => Inside3 F K h (a ⇒ b) f g k ∧
    ∀ x y z, Rel D F K h a x y z → Rel D F K h b (f x) (g y) (k z)

theorem entries {x y z : F.Value a} (p : Rel D F K h a x y z) : Inside3 F K h a x y z := by
  cases a <;> exact p.1

theorem view (D : Closed) (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) :
    (∀ x y z, Rel D F K h a x y z → ∀ n, Holds D a.result n
      ((F.view a).down x n) ((F.view a).down y n) ((F.view a).down z n)) ∧
    (∀ s t u, Inside3 F K h a ((F.view a).up s) ((F.view a).up t) ((F.view a).up u) →
      (∀ n, Holds D a.result n (s n) (t n) (u n)) →
      Rel D F K h a ((F.view a).up s) ((F.view a).up t) ((F.view a).up u)) := by
  induction a with
  | atom i =>
    refine ⟨fun _ _ _ p => p.2,?_⟩
    intro s t u v p
    refine ⟨v,?_⟩
    intro n c w y z
    obtain ⟨l,e,m⟩ := (F.clipped t _ _).mp y
    exact (F.clipped s _ _).mpr ⟨l,p n c w e ((F.clipped u _ _).mp z).2.1,m⟩
  | arr a b ia ib =>
    constructor
    · intro f g k p n c w y z
      have hp := probe F K h a n
      have r := ia.2 _ _ _ ⟨hp,hp,hp⟩ (fun _ _ _ e _ => e)
      have q := ib.1 _ _ _ (p.2 _ _ _ r) (n+1)
      simp only [Frame.view] at y z ⊢
      obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp y
      obtain ⟨u,m,eq⟩ := Option.map_eq_some_iff.mp z
      cases eq
      exact Option.map_eq_some_iff.mpr ⟨t,q _ (D.body w) e m,rfl⟩
    · intro s t u v p
      refine ⟨v,?_⟩
      intro x y z r
      obtain ⟨l,m,k⟩ := entries r
      exact ib.2 (fun n => Frame.combine a (s n) ((F.view a).down x n))
        (fun n => Frame.combine a (t n) ((F.view a).down y n))
        (fun n => Frame.combine a (u n) ((F.view a).down z n))
        ⟨inside_app v.1 l,inside_app v.2.1 m,inside_app v.2.2 k⟩
        (fun n => combine D a (p n) (ia.1 _ _ _ r n))

theorem along (fit : 3 ≤ d) {w : World F.Base d} {v : Fin w.n → F.Value a} {q : Bool}
    (r : Der K F.interp d w a v q) (i j k : Fin w.n)
    (p : ∀ {b x}, w.given b x → Rel D F K h b (x i) (x j) (x k)) :
    Rel D F K h a (v i) (v j) (v k) := by
  induction r with
  | var g => exact p g
  | @con _ t l hc =>
    have c := (Rows.sides (constant_below (F := F) (h := h) hc)).1
    exact (view D F K h t).2 (fun _ => some (.con l)) _ _ ⟨c,c,c⟩ (fun _ _ _ e _ => e)
  | app _ _ l m => exact (l i j k p).2 _ _ _ (m i j k p)
  | base _ ih => exact ih i j k p
  | @lam _ t _ _ l ih =>
    have a := Der.lam l
    refine ⟨⟨at_row a i (fun g => (entries (p g)).1),
      at_row a j (fun g => (entries (p g)).2.1),at_row a k (fun g => (entries (p g)).2.2)⟩,?_⟩
    intro x y z e
    apply ih fit (Fork.triple i j k) (Fork.triple x y z) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
    intro b u g
    cases g with
    | old r => exact p r
    | fresh => exact e

theorem self (D : Closed) (fit : 3 ≤ d) {x : F.Value a} (p : Inside F K h a x) :
    Rel D F K h a x x x := by
  apply along fit p (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)
  rintro b v ⟨l,rfl⟩
  have hp := probe F K h b l
  exact (view D F K h _).2 _ _ _ ⟨hp,hp,hp⟩ (fun _ _ _ e _ => e)

theorem swap {x y z : F.Value a} (p : Rel D F K h a x y z) : Rel D F K h a x z y := by
  induction a with
  | atom i => exact ⟨⟨p.1.1,p.1.2.2,p.1.2.1⟩,fun n c w y z => p.2 n c w z y⟩
  | arr a b ia ib =>
    exact ⟨⟨p.1.1,p.1.2.2,p.1.2.1⟩,fun _ _ _ r => ib (p.2 _ _ _ (ia r))⟩

theorem ask_three (fit : 3 ≤ d) {x y z : F.Value a} (p : Rel D F K h a x y z)
    {q : Query F a} (u : Valid F K h a q) :
    Holds D a.result (slot F a q) (ask F a x q) (ask F a y q) (ask F a z q) := by
  induction a with
  | atom i => exact p.2 q
  | arr a b _ ih => exact ih (p.2 _ _ _ (self D fit u.1)) u.2

end Matching.Meet
