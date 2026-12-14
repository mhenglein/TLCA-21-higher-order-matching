import RootBit

/-! A logical preorder for one output test. The relation for a reflected
prefix is needed before the full application reaches a ground type. -/
namespace Matching.RootBit

open Rows CallDemand

variable {F : Frame} {K : Sig} {d i n : Nat} {h : 2 ≤ d}
  {a b : Ty} {G : Goal}

def Quote (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal) (a : Ty) (x y : F.Value a) :=
  ∀ n c, Down F K h G a n c →
    (F.view a).down x n = some c → (F.view a).down y n = some c

def Prefix (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal) (a : Ty)
    (s r : Frame.PartialCode) :=
  ∀ n c, Up F K h G a n c → s n = some c → r n = some c

def Order (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal) :
    (a : Ty) → F.Value a → F.Value a → Prop
  | .atom i, x, y => Inside F K h (.atom i) x ∧ Inside F K h (.atom i) y ∧
      Quote F K h G (.atom i) x y
  | .arr a b, f, g => Inside F K h (a ⇒ b) f ∧ Inside F K h (a ⇒ b) g ∧
      ∀ x y, Order F K h G a x y → Order F K h G b (f x) (g y)

theorem sides {x y : F.Value a} (p : Order F K h G a x y) :
    Inside F K h a x ∧ Inside F K h a y := by
  cases a <;> exact ⟨p.1,p.2.1⟩

theorem append {s r : Frame.PartialCode} {x y : F.Value a}
    (ps : Inside F K h (a ⇒ b) ((F.view (a ⇒ b)).up s))
    (px : Inside F K h a x)
    (q : Prefix F K h G (a ⇒ b) s r) (v : Quote F K h G a x y) :
    Prefix F K h G b (fun j => Frame.combine a (s j) ((F.view a).down x j))
      (fun j => Frame.combine a (r j) ((F.view a).down y j)) := by
  intro n c u e
  dsimp only at e ⊢
  cases f : s n with
  | none => rw [f] at e; cases e
  | some t =>
    cases z : (F.view a).down x n with
    | none => rw [z] at e; simp [Frame.combine] at e
    | some l =>
      rw [f,z] at e
      cases e
      rw [q n t (left u px z) f, v n l (right u ps f) z]
      rfl

theorem both (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal) (a : Ty) :
    (∀ x y, Order F K h G a x y → Quote F K h G a x y) ∧
    (∀ s r, Inside F K h a ((F.view a).up s) → Inside F K h a ((F.view a).up r) →
      Prefix F K h G a s r → Order F K h G a ((F.view a).up s) ((F.view a).up r)) := by
  induction a with
  | atom i =>
    refine ⟨fun _ _ p => p.2.2,?_⟩
    intro s r hs hr v
    refine ⟨hs,hr,?_⟩
    intro n c u e
    obtain ⟨l,w,m⟩ := (F.clipped s n c).mp e
    exact (F.clipped r n c).mpr ⟨l,v n c (base u l m) w,m⟩
  | arr a b ia ib =>
    constructor
    · intro f g p n c u e
      have hp := probe F K h a n
      have pr := ia.2 _ _ hp hp (fun _ _ _ e => e)
      have q := ib.1 _ _ (p.2.2 _ _ pr)
      simp only [Frame.view] at e ⊢
      obtain ⟨t,v,rfl⟩ := Option.map_eq_some_iff.mp e
      exact Option.map_eq_some_iff.mpr ⟨t,q _ _ (body u) v,rfl⟩
    · intro s r hs hr v
      refine ⟨hs,hr,?_⟩
      intro x y p
      exact ib.2 (fun j => Frame.combine a (s j) ((F.view a).down x j))
        (fun j => Frame.combine a (r j) ((F.view a).down y j))
        (inside_app hs (sides p).1) (inside_app hr (sides p).2)
        (append hs (sides p).1 v (ia.1 x y p))

theorem transport {w : World F.Base d} {v : Fin w.n → F.Value a} {q : Bool}
    (p : Der K F.interp d w a v q) (j k : Fin w.n)
    (g : ∀ {b} {x : Fin w.n → F.Value b}, w.given b x → Order F K h G b (x j) (x k)) :
    Order F K h G a (v j) (v k) := by
  induction p with
  | var z => exact g z
  | @con _ t l hc =>
    have c := (Rows.sides (constant_below (F := F) (h := h) hc)).1
    exact (both F K h G t).2 (fun _ => some (.con l)) _ c c (fun _ _ _ e => e)
  | app _ _ ihf ihx => exact (ihf j k g).2.2 _ _ (ihx j k g)
  | base _ ih => exact ih j k g
  | @lam w a b f l ih =>
    have hd := Der.lam l
    refine ⟨at_row hd j (fun z => (sides (g z)).1),at_row hd k (fun z => (sides (g z)).2),?_⟩
    intro x y r
    let s : Fin 2 → Fin w.n := fun n => if n = 0 then j else k
    let z : Fin 2 → F.Value a := fun n => if n = 0 then x else y
    apply ih h s z (0 : Fin 2) (1 : Fin 2)
    intro t v u
    cases u with
    | old e => exact g e
    | fresh => exact r

theorem same (G : Goal) {v : F.Value a} (p : Inside F K h a v) :
    Order F K h G a v v := by
  apply transport p (0 : Fin 1) (0 : Fin 1)
  rintro b y ⟨m,rfl⟩
  have hp := probe F K h b m
  exact (both _ _ _ _ b).2 _ _ hp hp (fun _ _ _ e => e)

theorem chain {x y z : F.Value a} (p : Order F K h G a x y)
    (q : Order F K h G a y z) : Order F K h G a x z := by
  induction a with
  | atom => exact ⟨p.1,q.2.1,fun n c t e => q.2.2 n c t (p.2.2 n c t e)⟩
  | arr _ _ _ ih =>
    exact ⟨p.1,q.2.1,fun u v r => ih (p.2.2 u v r) (q.2.2 v v (same G (sides r).2))⟩

end Matching.RootBit
