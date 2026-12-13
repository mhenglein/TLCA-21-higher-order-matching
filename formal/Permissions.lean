import Blanks

/-! Marking an answer head controls the input syntax it can use.
At a function type the argument has two versions. A call may request
all of its input or suppress the rigid heads in that input. A suppressed
input can still call an earlier argument, with its own permissions.

Count the different permissions needed for the whole output at once.
Each readback head pays for at most K of them. -/

namespace Matching.Permissions
open Visibility Frontier

/-- Component number and path to the head, in reverse order. -/
abbrev Tag := Nat × List Bool
abbrev Mask := Tag → Bool
abbrev Gate := Mask → Bool

def Covers (m : Mask) (xs : List Tag) := ∀ x ∈ xs, m x = true

def Cost (d : Nat) (g : Gate) :=
  ∃ xs : List Tag, xs.length ≤ d ∧ ∀ m, g m = true ↔ Covers m xs

def openGate : Gate := fun _ => true

variable {a b : Ty} {Γ : Ctx} {j k d h : Nat} {g u : Gate}

theorem together (m : Mask) (xs ys : List Tag) :
    Covers m (xs ++ ys) ↔ Covers m xs ∧ Covers m ys := by
  simp only [Covers,List.mem_append]
  exact ⟨fun p => ⟨fun x v => p x (.inl v),fun x v => p x (.inr v)⟩,
    fun ⟨p,q⟩ x v => v.elim (p x) (q x)⟩

theorem free (d : Nat) : Cost d openGate :=
  ⟨[],Nat.zero_le _,fun m => by simp [Covers,openGate]⟩

theorem one (x : Tag) : Cost 1 (fun m => m x) :=
  ⟨[x],Nat.le_refl _,fun m => by simp [Covers]⟩

theorem Cost.more (p : Cost d g) (l : d ≤ h) : Cost h g := by
  obtain ⟨xs,c,w⟩ := p
  exact ⟨xs,Nat.le_trans c l,w⟩

theorem Cost.and (p : Cost d g) (q : Cost h u) : Cost (d+h) (fun m => g m && u m) := by
  obtain ⟨xs,c,w⟩ := p
  obtain ⟨ys,f,t⟩ := q
  exact ⟨xs ++ ys,by rw [List.length_append]; exact Nat.add_le_add c f,
    fun m => by simp only [Bool.and_eq_true,w,t,together]⟩

def high : Code → Nat
  | .con i => i+1
  | .var _ => 0
  | .app _ f s => max (high f) (high s)
  | .lam t => high t

/-- A mask that keeps the listed tags gives the original output.
    If a listed permission is missing, a marker survives. -/
def Tracks (j : Nat) (xs : List Tag) (c : Code) (v : Mask → Code) :=
  ∀ m, Fills j (v m) c ∧ (Covers m xs → v m = c) ∧ (high (v m) ≤ j → Covers m xs)

def Reads (j k d : Nat) (t : Spine) (v : Mask → Spine) :=
  ∀ n, ∃ xs : List Tag, xs.length + d ≤ k * heads (t n) ∧
    Tracks j xs (t n) (fun m => v m n)

def Value : Ty → Type
  | .atom _ => Spine
  | .arr a b => (Bool → Value a) → Value b

def blank (j : Nat) : (a : Ty) → Value a
  | .atom _ => fun _ => .con j
  | .arr _ b => fun _ => blank j b

def allow (j : Nat) (a : Ty) (r : Bool) (x : Value a) : Value a :=
  if r then x else blank j a

structure Reflect (a : Ty) where
  down : Value a → Spine
  up : Spine → Value a

def view (j : Nat) : (a : Ty) → Reflect a
  | .atom _ => ⟨id,id⟩
  | .arr a b =>
    let A := view j a
    let B := view j b
    ⟨fun f n => .lam (B.down (f (fun r => allow j a r (A.up (fun _ => .var n)))) (n+1)),
     fun s x => B.up (fun n => .app a (s n) (A.down (x true) n))⟩

/-- A function in an answer (p = true) can choose one permission for
    its input. A function in the input can pass an accumulated gate. -/
def quota (k : Nat) (p : Bool) := if p then 1 else k

def Good (j k : Nat) (p : Bool) : (a : Ty) → Obj a → (Mask → Value a) → Prop
  | .atom _, x, y => Reads j k 0 x y
  | .arr a b, f, z =>
    ∀ (x : Obj a) (y : Mask → Bool → Value a),
      (∀ g, Cost (quota k p) g → Good j k (!p) a x (fun m => y m (g m))) →
      Good j k p b (f x) (fun m => z m (y m))

def Quoted (j k : Nat) (a : Ty) (x : Obj a) (y : Mask → Value a) :=
  Reads j k 0 ((bridge a).down x) (fun m => (view j a).down (y m))

def Neutral (j k : Nat) (a : Ty) (x : Obj a) (y : Mask → Value a) :=
  ∃ (s : Spine) (v : Mask → Spine) (g : Gate), Cost k g ∧ Reads j k k s v ∧
    x = (bridge a).up s ∧ ∀ m, y m = allow j a (g m) ((view j a).up (v m))

variable {p : Bool} {x : Obj a} {y : Mask → Value a}

theorem fixed (a : Ty) (i : Nat) (hg : Cost k g) :
    Neutral j k a (rigid a i) (fun m => allow j a (g m) ((view j a).up (fun _ => .con i))) :=
  ⟨fun _ => .con i,fun _ _ => .con i,g,hg,
    fun _ => ⟨[],by simp [heads],fun _ => ⟨.same _,fun _ => rfl,by simp [Covers]⟩⟩,
    rfl,fun _ => rfl⟩

theorem fresh (a : Ty) (n : Nat) (hg : Cost k g) :
    Neutral j k a ((bridge a).up (fun _ => .var n))
      (fun m => allow j a (g m) ((view j a).up (fun _ => .var n))) :=
  ⟨fun _ => .var n,fun _ _ => .var n,g,hg,
    fun _ => ⟨[],by simp [heads],fun _ => ⟨.same _,fun _ => rfl,by simp [Covers]⟩⟩,
    rfl,fun _ => rfl⟩

theorem applied {f : Obj (a ⇒ b)} {z : Mask → Value (a ⇒ b)}
    {w : Mask → Bool → Value a} (hf : Neutral j k (a ⇒ b) f z)
    (hw : Quoted j k a x (fun m => w m true)) :
    Neutral j k b (f x) (fun m => z m (w m)) := by
  obtain ⟨s,v,G,c,r,rfl,hz⟩ := hf
  refine ⟨fun n => .app a (s n) ((bridge a).down x n),
    fun m n => .app a (v m n) ((view j a).down (w m true) n),G,c,?_,rfl,?_⟩
  · intro n
    obtain ⟨xs,l,t⟩ := r n
    obtain ⟨ys,d,u⟩ := hw n
    refine ⟨xs ++ ys,?_,?_⟩
    · rw [List.length_append,heads,Nat.mul_add]
      omega
    · intro m
      obtain ⟨f,e,h⟩ := t m
      obtain ⟨f',e',h'⟩ := u m
      refine ⟨.app a f f',?_,?_⟩
      · intro hh
        obtain ⟨i,r⟩ := (together m xs ys).mp hh
        exact congr (congrArg (Code.app a) (e i)) (e' r)
      · intro l
        exact (together m xs ys).mpr ⟨h (Nat.le_trans (Nat.le_max_left _ _) l),
          h' (Nat.le_trans (Nat.le_max_right _ _) l)⟩
  · intro m
    simp only [hz]
    cases G m <;> rfl

theorem spend {i : Nat} {x : Obj (.atom i)} {y : Mask → Value (.atom i)}
    (p : Neutral j k (.atom i) x y) : Reads j k 0 x y := by
  obtain ⟨s,v,G,⟨xs,d,c⟩,r,rfl,h⟩ := p
  intro n
  obtain ⟨ys,l,t⟩ := r n
  refine ⟨xs ++ ys,?_,?_⟩
  · change _ ≤ k * heads (x n)
    rw [List.length_append]
    omega
  · intro m
    simp only [h]
    cases eq : G m with
    | true =>
      obtain ⟨a,b,e⟩ := t m
      exact ⟨a,fun w => b ((together m xs ys).mp w).2,
        fun w => (together m xs ys).mpr ⟨(c m).mp eq,e w⟩⟩
    | false =>
      refine ⟨Fills.hole (x n),?_,?_⟩
      · intro w
        exact False.elim (Bool.false_ne_true (eq.symm.trans ((c m).mpr ((together m xs ys).mp w).1)))
      · intro w
        exact False.elim (Nat.not_succ_le_self j w)

theorem bounded (ok : 1 ≤ k) (p : Bool) : quota k p ≤ k := by
  cases p
  · exact Nat.le_refl _
  · exact ok

theorem read_up (j k : Nat) (ok : 1 ≤ k) (a : Ty) (p : Bool) :
    (∀ x y, Good j k p a x y → Quoted j k a x y) ∧
    (∀ x y, Neutral j k a x y → Good j k p a x y) := by
  induction a generalizing p with
  | atom i => exact ⟨fun _ _ w => w,fun _ _ w => spend w⟩
  | arr a b ha hb =>
    constructor
    · intro f z h n
      rw [Good] at h
      let x := (bridge a).up (fun _ => .var n)
      let y : Mask → Bool → Value a := fun _ r => allow j a r ((view j a).up (fun _ => .var n))
      have v := h x y (fun g l => (ha (!p)).2 _ _ (fresh _ n (l.more (bounded ok p))))
      obtain ⟨xs,l,w⟩ := (hb p).1 _ _ v (n+1)
      refine ⟨xs,l,?_⟩
      intro m
      obtain ⟨u,r,d⟩ := w m
      exact ⟨.lam u,fun c => congrArg Code.lam (r c),d⟩
    · intro f z h
      rw [Good]
      intro x w r
      exact (hb p).2 _ _ (applied (w := w) h ((ha (!p)).1 _ _ (r _ (free _))))

end Matching.Permissions
