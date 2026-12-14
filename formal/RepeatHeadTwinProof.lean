import RepeatHeadTwinPulse

/-! The supplied C, V, y and s are fixed by a trial. The incoming
h at a block can be any unary variable in its scope. -/
namespace Matching.RepeatHead

open Profile (Mask full)
open Examples (A)
open Twin (Slots Under Test below)
open Counting (D)
open Saturation (Form)
open Visit (size)

def upSlots (z : Slots Γ) (a : Ty) : Slots (a :: Γ) :=
  ⟨.vs z.c,.vs z.v,.vs z.y,.vs z.s,.vs z.h,.vs z.x⟩

def takeH (z : Slots Γ) (h : Var Γ D) : Slots Γ := {z with h := h}

/-- Select blocks on a single path, allowing arbitrary gaps. -/
inductive Path : {Γ : Ctx} → Slots Γ → {a : Ty} → Tm Γ a → Nat → Prop
  | stop (z : Slots Γ) (t : Tm Γ a) : Path z t 0
  | lam {z : Slots Γ} {w : Tm (a :: Γ) b} {n} :
      Path (upSlots z a) w n → Path z (.lam w) n
  | left {z : Slots Γ} {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} {n} :
      Path z f n → Path z (.app f t) n
  | right {z : Slots Γ} {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} {n} :
      Path z t n → Path z (.app f t) n
  | block {z : Slots Γ} {w : Tm (Under Γ) A} {n} (h : Var Γ D) :
      Path (below z) w n → Path z (site (takeH z h) w) (n+1)

def except (j : Nat) : Mask := fun i => decide (j ≠ i)

def Sees (z : Slots Γ) (s : Test) (m : Mask) (b t : Tm Γ a) :=
  ∀ e : Inputs Γ, Active s z e → eval (codes m) e b = eval rigid e t

def Dark (z : Slots Γ) (t v : Tm Γ a) :=
  ∀ e : Inputs Γ, Blind z e → eval rigid e t = eval rigid e v

structure Proof (K : Sig) (q : Bool) (z : Slots Γ) (d n : Nat)
    (t : Tm Γ a) (b : Test → Tm Γ a) : Prop where
  all : ∀ m : Mask, (∀ j, d ≤ j → m j) → ∀ s, Sees z s m (b s) t
  edit : ∀ j, d ≤ j → j < d+n → ∃ v, Less K q t v ∧
    (∀ s, Sees z s (except j) (b s) v) ∧ (j ≠ d → Dark z t v)

variable {Γ : Ctx} {K : Sig} {a b : Ty} {t v : Tm Γ a} {q : Bool}

theorem unchanged_all (t : Tm Γ a) :
    ∃ b : Tm Γ a, ∀ m e, eval (codes m) e b = eval rigid e t :=
  eval_fixed t (Δ := Γ) (fun _ e => e) (fun x => .var x)

theorem Less.lam {w v : Tm (a :: Γ) b} (l : Less K true w v) :
    Less K true (.lam w) (.lam v) := ⟨Long.lam l.form,l.valid,l.smaller,l.stable.lam⟩

theorem Less.left {f h : Tm Γ (a ⇒ b)} (l : Form (.app f t) q) (u : Uses K t)
    (p : Less K false f h) : Less K q (.app f t) (.app h t) :=
  ⟨Visit.unite l p.form (Visit.parts l).2,⟨p.valid,u⟩,
   Nat.add_lt_add_right p.smaller _,p.stable.app (RepeatHead.stable _)⟩

theorem Less.right {f : Tm Γ (a ⇒ b)} (l : Form (.app f t) q) (u : Uses K f)
    (p : Less K true t v) : Less K q (.app f t) (.app f v) :=
  ⟨Visit.unite l (Visit.parts l).1 p.form,⟨u,p.valid⟩,
   Nat.add_lt_add_left p.smaller _,(RepeatHead.stable _).app p.stable⟩

theorem Less.site {z : Slots Γ} {w v : Tm (Under Γ) A} (p : Less K true w v) :
    Less K q (site z w) (site z v) := by
  refine ⟨Visit.ends (Twin.long_step p.form),uses_site _ p.valid,?_,p.stable.site _⟩
  rw [site_size,site_size]
  exact Nat.add_lt_add_left p.smaller _

end Matching.RepeatHead
