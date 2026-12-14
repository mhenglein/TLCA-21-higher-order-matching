import ForkLoss

/-! A three-row test at any type. At a chosen code the first
row has to match the success bit of one of the two other rows.
At every proper part it must match both. -/
namespace Matching.Neutral

open Rows CallDemand RootBit

variable {F : Frame} {K : Sig} {d i n : Nat} {h : 2 ≤ d}
  {a b : Ty} {c : Code}

def Pick (p q r : Prop) := (p ↔ q) ∨ (p ↔ r)

def Row (c : Code) (x y z : Option Code) :=
  Pick (x = some c) (y = some c) (z = some c) ∧
    ∀ t ∈ c.parts, t.parts.length < c.parts.length →
      (x = some t ↔ y = some t) ∧ (x = some t ↔ z = some t)

theorem row_self (c : Code) (x : Option Code) : Row c x x x :=
  ⟨.inl Iff.rfl,fun _ _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem row_agree {x y z : Option Code}
    (g : ∀ t ∈ c.parts, (x = some t ↔ y = some t) ∧ (x = some t ↔ z = some t)) :
    Row c x y z :=
  ⟨.inl (g _ c.held).1,fun t m _ => g t m⟩

theorem clip_row (F : Frame) {s u v : Frame.PartialCode} (p : Row c (s n) (u n) (v n)) :
    Row c (F.read (F.clip s) n) (F.read (F.clip u) n) (F.read (F.clip v) n) := by
  constructor
  · simp only [Pick,Frame.clipped]
    rcases p.1 with e|e
    · left; rw [e]
    · right; rw [e]
  · intro t m l
    obtain ⟨w,e⟩ := p.2 t m l
    simp [Frame.clipped,← w,← e]

theorem combine_iff (a : Ty) {s u : Option Code} {z : Code} :
    Frame.combine a s u = some z ↔
    ∃ t r, z = .app a t r ∧ s = some t ∧ u = some r := by
  cases s <;> cases u <;> simp [Frame.combine,eq_comm]

theorem pair_row (a : Ty) {s u v x y z : Option Code} (p : Row c s u v) (q : Row c x y z) :
    Row c (Frame.combine a s x) (Frame.combine a u y) (Frame.combine a v z) := by
  apply row_agree
  intro t m
  have shift (r f : Code) (e : t = .app a r f) :
      ((s = some r ↔ u = some r) ∧ (s = some r ↔ v = some r)) ∧
      ((x = some f ↔ y = some f) ∧ (x = some f ↔ z = some f)) := by
    subst t
    have l := CallHead.part_le m
    simp only [Code.parts,List.length_cons,List.length_append] at l
    exact ⟨p.2 r ((subparts m).1 (by simp [Code.parts,r.held])) (by omega),
      q.2 f ((subparts m).1 (by simp [Code.parts,f.held])) (by omega)⟩
  simp only [combine_iff]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> rintro ⟨r,f,e,l,w⟩ <;>
    obtain ⟨⟨a₁,a₂⟩,b₁,b₂⟩ := shift r f e
  · exact ⟨r,f,e,a₁.mp l,b₁.mp w⟩
  · exact ⟨r,f,e,a₁.mpr l,b₁.mpr w⟩
  · exact ⟨r,f,e,a₂.mp l,b₂.mp w⟩
  · exact ⟨r,f,e,a₂.mpr l,b₂.mpr w⟩

theorem wrap_row {x y z : Option Code} (p : Row c x y z) :
    Row c (x.map Code.lam) (y.map Code.lam) (z.map Code.lam) := by
  apply row_agree
  intro t m
  cases t with
  | lam r =>
    have l := CallHead.part_le m
    simp only [Code.parts,List.length_cons] at l
    obtain ⟨h,k⟩ := p.2 r ((subparts m).1 (by simp [Code.parts,r.held])) (by omega)
    simp [Option.map_eq_some_iff,← h,← k]
  | _ => simp [Option.map_eq_some_iff]

def Choice (F : Frame) (c : Code) : (a : Ty) → F.Value a → F.Value a → F.Value a → Prop
  | .atom _, x, y, z => ∀ n, Row c (F.read x n) (F.read y n) (F.read z n)
  | .arr a b, f, g, k => ∀ x y z, Choice F c a x y z → Choice F c b (f x) (g y) (k z)

theorem choose_view (F : Frame) (c : Code) (a : Ty) :
    (∀ x y z, Choice F c a x y z → ∀ n, Row c
      ((F.view a).down x n) ((F.view a).down y n) ((F.view a).down z n)) ∧
    (∀ s u v, (∀ n, Row c (s n) (u n) (v n)) →
      Choice F c a ((F.view a).up s) ((F.view a).up u) ((F.view a).up v)) := by
  induction a with
  | atom i => exact ⟨fun _ _ _ p => p,fun s u v p n => clip_row F (p n)⟩
  | arr a b ia ib =>
    constructor
    · intro f g k p n
      have r := ia.2 (fun _ => some (.var n)) _ _ (fun _ => row_self _ _)
      exact wrap_row (ib.1 _ _ _ (p _ _ _ r) (n+1))
    · intro s u v p x y z r
      exact ib.2 (fun n => Frame.combine a (s n) ((F.view a).down x n))
        (fun n => Frame.combine a (u n) ((F.view a).down y n))
        (fun n => Frame.combine a (v n) ((F.view a).down z n))
        (fun n => pair_row a (p n) (ia.1 _ _ _ r n))

theorem choose_along (fit : 3 ≤ d) {w : World F.Base d}
    {v : Fin w.n → F.Value a} {q : Bool} (r : Der K F.interp d w a v q)
    (i j k : Fin w.n)
    (p : ∀ {b x}, w.given b x → Choice F c b (x i) (x j) (x k)) :
    Choice F c a (v i) (v j) (v k) := by
  induction r with
  | var g => exact p g
  | @con _ _ l _ =>
    exact (choose_view F c _).2 (fun _ => some (.con l)) _ _ (fun _ => row_self _ _)
  | app _ _ l m => exact l i j k p _ _ _ (m i j k p)
  | base _ ih => exact ih i j k p
  | @lam _ t _ _ _ ih =>
    intro x y z rel
    apply ih fit (Fork.triple i j k) (Fork.triple x y z) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
    intro b u g
    cases g with
    | old e => exact p e
    | fresh => exact rel

theorem choose_fixed (fit : 3 ≤ d) {x : F.Value a} (p : Inside F K h a x) :
    Choice F c a x x x := by
  apply choose_along fit p (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)
  rintro b v ⟨l,rfl⟩
  exact (choose_view F c _).2 (fun _ => some (.var l)) _ _ (fun _ => row_self _ _)

end Matching.Neutral
