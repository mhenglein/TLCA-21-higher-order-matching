import RepeatHead
import TwinLong

/-! One original Twin step, with the entire tail left open. The
tail can use any of the five new variables or any older one. -/
namespace Matching.RepeatHead

open Twin (Slots Test Under deeper four five)
open Examples (A)
open Counting (D)
open Visit (size)

abbrev Endo := Spine → Spine
abbrev XTy := D ⇒ D ⇒ D ⇒ D ⇒ D ⇒ A
abbrev Tail := Endo → Endo → Endo → Endo → Endo → Spine

def site (z : Slots Γ) (w : Tm (Under Γ) A) : Tm Γ A :=
  Twin.step z (.var (four z.y)) w

def onTail (e : Inputs Γ) (w : Tm (Under Γ) A) : Tail :=
  fun p q u v k => eval rigid (deeper e p q u v k) w

def idleTail (w : Tail) (q : Endo) := w id q id id id
def liveTail (s : Test) (w : Tail) (b q : Endo) : Spine :=
  match s with
  | .order => w b q id b b
  | .count => w b q b id id
  | .other => w b q id b id

def live (s : Test) (h : Endo) (w : Tail) : Spine :=
  idleTail w (fun z => h (liveTail s w h (fun _ => z)))

variable {Γ : Ctx} {s : Test} {z : Slots Γ} {e : Inputs Γ}
  {w : Tm (Under Γ) A} {K : Sig}

def program (c v : Obj Twin.J) (y : Obj Choice.Duo) (s : Obj Twin.S) (h : Endo)
    (w : Tail) : Spine :=
  c (Twin.make (rigid A 0) h) fun p q =>
    v (Twin.make (rigid A 0) p) fun u r =>
      y (fun k => s u k (k (w p q u r k))) (fun b => r (b (rigid A 0)))

theorem site_run (z : Slots Γ) (e : Inputs Γ) (w : Tm (Under Γ) A) :
    eval rigid e (site z w) = program (e z.c) (e z.v) (e z.y) (e z.s) (e z.h) (onTail e w) :=
  rfl

def Active (s : Test) (z : Slots Γ) (e : Inputs Γ) :=
  ∀ h w, program (e z.c) (e z.v) (e z.y) (e z.s) h w = live s h w

def Blind (z : Slots Γ) (e : Inputs Γ) :=
  ∀ h w, program (e z.c) (e z.v) (e z.y) (e z.s) h w = rigid A 0

theorem Active.see (p : Active s z e) (w : Tm (Under Γ) A) :
    eval rigid e (site z w) = live s (e z.h) (onTail e w) :=
  (site_run _ _ _).trans (p _ _)

theorem Blind.see (p : Blind z e) (w : Tm (Under Γ) A) :
    eval rigid e (site z w) = rigid A 0 :=
  (site_run _ _ _).trans (p _ _)

theorem peel {a b : Ty} {v : Tm (a :: Γ) b} (l : Long (.lam v)) : Long v := by
  cases l; assumption

theorem site_form (l : Long (site z w)) : Long w := by
  have a := peel (peel (Visit.parts (q := true) l).2)
  have b := peel (peel (Visit.parts (q := true) a).2)
  have c := peel (Visit.parts (q := false) (Visit.parts (q := true) b).1).2
  exact (Visit.parts (q := true) (Visit.parts (q := true) c).2).2

theorem site_uses (g : Uses K (site z w)) : Uses K w := g.2.2.1.2.2.2

theorem uses_site (z : Slots Γ) (g : Uses K w) : Uses K (site z w) := by
  simp [site,Twin.step,Twin.offer,Twin.leftBody,Twin.rightBody,Twin.eta,Uses,g,Allowed]

theorem site_size (z : Slots Γ) (w : Tm (Under Γ) A) : size (site z w) = 18 + size w := by
  simp only [site,Twin.step,Twin.offer,Twin.leftBody,Twin.rightBody,Twin.eta,
    size,code,Visibility.heads]
  omega

end Matching.RepeatHead
