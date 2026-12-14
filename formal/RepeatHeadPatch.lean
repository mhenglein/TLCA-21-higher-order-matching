import RepeatHeadTable

/-! Each subterm receives consecutive indices starting at d.
The edited term is ordinary syntax. The auxiliary denotation keeps
the switches for enclosing guards open until we reach them. -/
namespace Matching.RepeatHead

open Profile (Mask full enable left)
open Saturation (Form)
open Visit (size both_sizes)

structure Patch (Γ : Ctx) (a : Ty) where
  edit : Mask → Tm Γ a
  out : Mask → Inputs Γ → Table Γ → Obj a

structure Plan (A : Sig) (s : Seen Γ) (d n : Nat) (q : Bool)
    (t : Tm Γ a) (u : Patch Γ a) : Prop where
  all : u.edit full = t
  save : ∀ L, let v := u.edit (enable L)
              Form v q ∧ Uses A v ∧ size v + n + left L (d+n) ≤ size t + left L d
  agree : ∀ m e w, Fits s d n m e w → u.out m e w = eval rigid e (u.edit m)
  make : ∀ {Δ : Ctx} (e : State Δ Γ) (w : Supply Δ Γ), Ready e → Open w →
    Built (Γ := Δ) (a := a) (fun m g => u.out m (e m g) (w m g))

variable {Γ : Ctx} {A : Sig} {s : Seen Γ} {d n k : Nat} {q : Bool}
  {a b : Ty} {t : Tm Γ a} {u : Patch Γ a}

def fixed (t : Tm Γ a) : Patch Γ a := ⟨fun _ => t,fun _ e _ => eval rigid e t⟩

def add (a : Ty) (e : State Δ Γ) : State (a :: Δ) (a :: Γ) :=
  fun m g => extend (g .vz) (e m (pull shift g))

theorem Ready.add {Δ : Ctx} {e : State Δ Γ} (r : Ready e) (a : Ty) :
    Ready (RepeatHead.add a e) := by
  intro _ x
  cases x with
  | vz => exact .var _
  | vs x => exact (r x).ren shift

theorem eval_fixed {Δ : Ctx} (v : Tm Γ a) (e : State Δ Γ) (r : Ready e) :
    Built (Γ := Δ) (a := a) (fun m g => eval rigid (e m g) v) := by
  induction v generalizing Δ with
  | var x => exact r x
  | con j => exact .con _ _ _
  | app f x ih it => exact (ih _ r).app (it _ r)
  | @lam a Γ b v ih =>
    apply Built.close (a := a) (b := b)
    exact ih _ (r.add a)

theorem unchanged (l : Form t q) (g : Uses A t) :
    Plan A s d 0 q t (fixed t) := by
  constructor
  · rfl
  · exact fun _ => ⟨l,g,Nat.le_refl _⟩
  · exact fun _ _ _ _ => rfl
  · intro Δ e w r _
    exact eval_fixed _ e r

def join (f : Patch Γ (a ⇒ b)) (u : Patch Γ a) : Patch Γ b where
  edit m := .app (f.edit m) (u.edit m)
  out m e w := f.out m e w (u.out m e w)

theorem Plan.app {f : Tm Γ (a ⇒ b)} {v : Patch Γ (a ⇒ b)}
    (l : Form (.app f t) q) (p : Plan A s d n false f v) (w : Plan A s (d+n) k true t u) :
    Plan A s d (n+k) q (.app f t) (join v u) := by
  constructor
  · simp only [join,p.all,w.all]
  · intro L
    obtain ⟨h,g,j⟩ := p.save L
    obtain ⟨r,i,b⟩ := w.save L
    refine ⟨Visit.unite l h r,⟨g,i⟩,?_⟩
    dsimp only [join]
    rw [both_sizes,both_sizes,← Nat.add_assoc d n k]
    omega
  · intro m e y z
    have v₁ : Fits s d n m e y := fun x a j r b => z x a j r (by omega)
    have v₂ : Fits s (d+n) k m e y := fun x a j r b => z x a j (by omega) (by omega)
    simp only [join,p.agree _ _ _ v₁,w.agree _ _ _ v₂,eval]
  · intro _ e y r h
    exact (p.make e y r h).app (w.make e y r h)

end Matching.RepeatHead
