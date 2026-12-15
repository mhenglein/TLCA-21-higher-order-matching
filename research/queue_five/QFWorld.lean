import QFProduct

/-! # A simultaneous interpretation of arbitrary typed terms

A room names the frames, binary tags and ground ends that may be
captured. Moving to a larger room lets us open a function at new
variables. At ground type we require a single body, independent of
all numerical assignments and all interpretations of the operations.
-/

namespace Matching.Adversary.Five

structure Room where
  F : Type
  T : Type
  Z : Type

structure MapTo (r s : Room) where
  frame : r.F → s.F
  tag : r.T → s.T
  point : r.Z → s.Z

structure Scene (M E : Type) (r : Room) where
  o : Ops M E Nat
  bad : o.bad = 3
  p : r.F → Frame Nat
  b : r.T → B Nat
  z : r.Z → Nat

variable {M E : Type} {r s u : Room} {a b : Ty} {Γ : Ctx}

def stay (r : Room) : MapTo r r := ⟨id,id,id⟩

def MapTo.thenMap (i : MapTo r s) (j : MapTo s u) : MapTo r u :=
  ⟨j.frame ∘ i.frame,j.tag ∘ i.tag,j.point ∘ i.point⟩

def back (i : MapTo r s) (v : Scene M E s) : Scene M E r :=
  ⟨v.o,v.bad,v.p ∘ i.frame,v.b ∘ i.tag,v.z ∘ i.point⟩

abbrev Ground (M E : Type) (r : Room) := Node M E r.F r.T r.Z
abbrev Family (M E : Type) (r : Room) (a : Ty) := Scene M E r → Value a

def realize (t : Ground M E r) (v : Scene M E r) := run v.o v.p v.b v.z t

def Linked {M E : Type} : (a : Ty) → {r : Room} → Family M E r a → Prop
  | .atom _, r, f => ∀ ⦃s : Room⦄ (i : MapTo r s),
    ∃ t : Ground M E s, ∀ v, f (back i v) = realize t v
  | .arr a b, r, f => ∀ ⦃s : Room⦄ (i : MapTo r s) (x : Family M E s a),
    Linked a x → Linked b (fun v => f (back i v) (x v))

theorem linked_back (i : MapTo r s) {x : Family M E r a} (h : Linked a x) :
    Linked a (fun v => x (back i v)) := by
  cases a with
  | atom => exact fun _ j => h (i.thenMap j)
  | arr => exact fun _ j => h (i.thenMap j)

theorem linked_app {f : Family M E r (a ⇒ b)} {x : Family M E r a}
    (hf : Linked (a ⇒ b) f) (hx : Linked a x) :
    Linked b (fun v => f v (x v)) := hf (stay r) x hx

theorem linked_bad (M E : Type) (r : Room) (a : Ty) :
    Linked a (fun _ : Scene M E r => lost a) := by
  induction a generalizing r with
  | atom =>
    intro s _
    exact ⟨.dead,fun v => v.bad.symm⟩
  | arr _ _ _ ih => exact fun _ _ _ _ => ih _

theorem linked_term (t : Tm Γ a) (g : Scene M E r → Assignment Nats Γ)
    (h : ∀ {b} (x : Var Γ b), Linked b (fun v => g v x)) :
    Linked a (fun v => eval failAt (g v) t) := by
  induction t generalizing r with
  | var x => exact h x
  | con => exact linked_bad _ _ _ _
  | app _ _ ih k => exact linked_app (ih g h) (k g h)
  | @lam Γ a b t ih =>
    intro s i x hx
    apply ih (fun v => extend (x v) (g (back i v)))
    intro _ y
    cases y with
    | vz => exact hx
    | vs j => exact linked_back i (h j)

theorem linked_closed (M E : Type) (r : Room) (t : Tm [] a) :
    Linked a (fun _ : Scene M E r => eval failAt blank t) :=
  linked_term t (fun _ => blank) (fun x => nomatch x)

theorem linked_body {x : Family M E r Gnd} (h : Linked Gnd x) :
    ∃ t : Ground M E r, ∀ v, x v = realize t v := h (stay r)

theorem linked_point (M E : Type) (z : r.Z) :
    Linked Gnd (fun v : Scene M E r => v.z z) :=
  fun _ i => ⟨.point (i.point z),fun _ => rfl⟩

theorem linked_field (M E : Type) (d : r.F) (j : Slot) :
    Linked Un (fun v : Scene M E r => v.p d j) := by
  intro s i x hx u k
  obtain ⟨t,h⟩ := hx k
  refine ⟨.field j (k.frame (i.frame d)) t,fun v => ?_⟩
  exact congrArg (v.p (k.frame (i.frame d)) j) (h v)

theorem linked_tag (M E : Type) (d : r.T) :
    Linked Bi (fun v : Scene M E r => v.b d) := by
  intro s i x hx u k y hy w j
  obtain ⟨l,a⟩ := hx (k.thenMap j)
  obtain ⟨t,b⟩ := hy j
  refine ⟨.tag (j.tag (k.tag (i.tag d))) l t,fun v => ?_⟩
  exact congr (congrArg (v.b (j.tag (k.tag (i.tag d)))) (a v)) (b v)

def underU (r : Room) : Room := ⟨r.F,r.T,Option r.Z⟩
def underB (r : Room) : Room := ⟨r.F,r.T,Bool ⊕ r.Z⟩
def child (r : Room) : Room := ⟨Option r.F,Bool ⊕ r.T,r.Z⟩
def root : Room := ⟨Unit,Unit,Empty⟩

theorem open_unary {f : Family M E r Un} (h : Linked Un f) :
    ∃ t : Ground M E (underU r),
      ∀ v, f v = fun x => run v.o v.p v.b (push x v.z) t := by
  let i : MapTo r (underU r) := ⟨id,id,some⟩
  obtain ⟨t,e⟩ := linked_body (h i _ (linked_point M E (r := underU r) none))
  refine ⟨t,fun v => ?_⟩
  funext x
  exact e ⟨v.o,v.bad,v.p,v.b,push x v.z⟩

theorem open_binary {f : Family M E r Bi} (h : Linked Bi f) :
    ∃ t : Ground M E (underB r),
      ∀ v, f v = fun l x => run v.o v.p v.b (two l x v.z) t := by
  let i : MapTo r (underB r) := ⟨id,id,Sum.inr⟩
  have l := linked_point M E (r := underB r) (.inl false)
  have z := linked_point M E (r := underB r) (.inl true)
  obtain ⟨t,e⟩ := linked_body (linked_app (h i _ l) z)
  refine ⟨t,fun v => ?_⟩
  funext x y
  exact e ⟨v.o,v.bad,v.p,v.b,two x y v.z⟩

abbrev Four (a : Ty) := Un ⇒ Un ⇒ Un ⇒ Un ⇒ a
abbrev OneChild := Four (Bi ⇒ Gnd)
abbrev TwoChild := Four (Bi ⇒ Bi ⇒ Gnd)
abbrev PutOp := Four (Bi ⇒ TwoChild ⇒ Gnd)
abbrev GetOp := Four (Bi ⇒ Bi ⇒ OneChild ⇒ Gnd)
abbrev StopOp := OneChild

def tuple {A : Type _} (a g d s : A) : Slot → A
  | .a => a
  | .g => g
  | .d => d
  | .s => s

def invoke {a : Ty} (k : Value (Four a)) (u : Frame Nat) : Value a :=
  k (u .a) (u .g) (u .d) (u .s)

theorem linked_invoke {f : Family M E r (Four a)} (h : Linked (Four a) f)
    (i : MapTo r s) (d : s.F) :
    Linked a (fun v => invoke (f (back i v)) (v.p d)) := by
  have good := linked_field M E (r := s) d
  exact linked_app (linked_app (linked_app (h i _ (good .a)) (good .g)) (good .d)) (good .s)

def enter (r : Room) : MapTo r (child r) := ⟨some,Sum.inr,id⟩

theorem open_one {f : Family M E r OneChild} (h : Linked OneChild f) :
    ∃ t : Ground M E (child r), ∀ v, (fun p b => invoke (f v) p (b false)) =
      fun (p : Frame Nat) (b : Tags Nat) => run v.o (push p v.p) (Sum.elim b v.b) v.z t := by
  have k := linked_invoke h (enter r) none
  obtain ⟨t,e⟩ := linked_body (linked_app k (linked_tag M E (r := child r) (.inl false)))
  refine ⟨t,fun v => ?_⟩
  funext p b
  exact e ⟨v.o,v.bad,push p v.p,Sum.elim b v.b,v.z⟩

theorem open_two {f : Family M E r TwoChild} (h : Linked TwoChild f) :
    ∃ t : Ground M E (child r), ∀ v, (fun p b => invoke (f v) p (b false) (b true)) =
      fun (p : Frame Nat) (b : Tags Nat) => run v.o (push p v.p) (Sum.elim b v.b) v.z t := by
  have k := linked_invoke h (enter r) none
  have good := fun j => linked_tag M E (r := child r) (.inl j)
  obtain ⟨t,e⟩ := linked_body (linked_app (linked_app k (good false)) (good true))
  refine ⟨t,fun v => ?_⟩
  funext p b
  exact e ⟨v.o,v.bad,push p v.p,Sum.elim b v.b,v.z⟩

def pack {a : Ty} (f : Frame Nat → Value a) : Value (Four a) :=
  fun x g d s => f (tuple x g d s)

theorem invoke_pack (f : Frame Nat → Value a) (p : Frame Nat) :
    invoke (pack f) p = f p := by
  apply congrArg f
  funext i
  cases i <;> rfl

def FrameLink (p : Scene M E r → Frame Nat) := ∀ j, Linked Un (fun v => p v j)

theorem FrameLink.backwards {p : Scene M E r → Frame Nat} (h : FrameLink p) (i : MapTo r s) :
    FrameLink (fun v => p (back i v)) := fun j => linked_back i (h j)

theorem linked_pack (f : Scene M E r → Frame Nat → Value a)
    (h : ∀ (s : Room) (i : MapTo r s) (p : Scene M E s → Frame Nat),
      FrameLink p → Linked a (fun v => f (back i v) (p v))) :
    Linked (Four a) (fun v => pack (f v)) := by
  intro s i x hx u j g hg w k d hd z l y hy
  refine h z (i.thenMap (j.thenMap (k.thenMap l)))
    (fun v => tuple (x (back j (back k (back l v)))) (g (back k (back l v)))
      (d (back l v)) (y v)) ?_
  intro slot
  cases slot with
  | a => exact linked_back (j.thenMap (k.thenMap l)) hx
  | g => exact linked_back (k.thenMap l) hg
  | d => exact linked_back l hd
  | s => exact hy

theorem open_frame {p : Scene M E r → Frame Nat} (h : FrameLink p) :
    ∃ t : Slot → Ground M E (underU r),
      ∀ v, p v = fun i x => run v.o v.p v.b (push x v.z) (t i) := by
  obtain ⟨a,ha⟩ := open_unary (h .a)
  obtain ⟨g,hg⟩ := open_unary (h .g)
  obtain ⟨d,hd⟩ := open_unary (h .d)
  obtain ⟨s,hs⟩ := open_unary (h .s)
  refine ⟨tuple a g d s,fun v => ?_⟩
  funext j
  cases j
  · exact ha v
  · exact hg v
  · exact hd v
  · exact hs v

end Matching.Adversary.Five
