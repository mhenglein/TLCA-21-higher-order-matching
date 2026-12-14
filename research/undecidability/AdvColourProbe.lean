import AdvColours
import AdvChain

/-! Three-input Church operations and their tests. Every operation
passing the diagonal selects one fixed place on positive arguments. -/
namespace Matching.Adversary.Colours

open Trim
open Powers (numeral fixes)

abbrev P := C ⇒ C ⇒ C ⇒ C
abbrev Mask := Hue → Bool

variable {Γ : Ctx}

def call (t : Tm Γ P) (s : Hue → Tm Γ C) : Tm Γ C :=
  .app (.app (.app t (s 0)) (s 1)) (s 2)

def numbers (x : Hue → Nat) : Hue → Tm Γ C := fun i => numeral (x i + 1)

def selects (t : Tm [] P) (i : Hue) :=
  ∀ x : Hue → Nat, Conv (call t (numbers x)) (numeral (x i + 1))

def plug (m : Mask) (z : Tm Γ C) (i : Hue) := if m i then z else one

def project (m : Mask) : Tm Γ (P ⇒ A) :=
  .lam (.lam (call (.var (.vs .vz)) (plug m (.var .vz))))

def arm (t : Tm Γ P) (m : Mask) := Tm.app (project m) t
def dia (t : Tm Γ P) := arm t (fun _ => true)
def singleM (i : Hue) : Mask := fun j => decide (i = j)
def others (i : Hue) : Mask := fun j => !singleM i j

theorem arm_eq (t : Tm Γ P) (m : Mask) (z : Tm Γ C) :
    Conv (.app (arm t m) z) (call t (plug m z)) := by
  apply by_eval
  intro e
  simp only [arm,project,call,plug,eval]
  cases m 0 <;> cases m 1 <;> cases m 2 <;> rfl

theorem first (t : Tm [] P) (m : Mask) :
    Conv (.app (arm t m) one) (call t (fun _ => one)) := by
  have e : plug m (one (Γ := [])) = fun _ => one := by
    funext i
    simp [plug]
  exact (arm_eq t m one).trans (by rw [e]; exact .refl _)

theorem second {t : Tm [] P} {i : Hue} (p : selects t i) (m : Mask) :
    Conv (.app (arm t m) two) (scale (m i)) := by
  let x (c : Hue) := if m c then 1 else 0
  have e : plug m (two (Γ := [])) = numbers x := by
    funext c
    cases h : m c <;> simp [plug,numbers,x,h] <;> rfl
  apply (arm_eq t m two).trans
  rw [e]
  apply (p x).trans
  unfold x
  cases m i <;> exact .refl _

theorem dia_fixes (t : Tm [] P) :
    fixes (dia t) ↔ ∃ i, selects t i := by
  let body : Tm (Powers.vector 3) C :=
    .app (.app (.app (sub empty t) (.var .vz)) (.var (.vs .vz))) (.var (.vs (.vs .vz)))
  have eq (x : Hue → Nat) : sub (Powers.actual x) body = call t (numbers x) := by
    unfold body
    change call (sub (Powers.actual x) (sub empty t)) (numbers x) = _
    rw [Powers.closed_sub]
  have a : Conv (.app (dia t) one) (sub (Powers.actual Powers.ones) body) := by
    rw [eq]
    exact first _ _
  have b : Conv (.app (dia t) two) (sub (Powers.actual Powers.twos) body) := by
    rw [eq]
    exact arm_eq _ _ _
  constructor
  · intro h
    obtain ⟨i,r⟩ := (Powers.calibrated body).mp ⟨a.symm.trans h.1,b.symm.trans h.2⟩
    exact ⟨i,fun x => by rw [← eq]; exact r x⟩
  · rintro ⟨i,p⟩
    exact ⟨(first _ _).trans (p Powers.ones),second p _⟩

def exclusive (t : Tm Γ P) (i : Hue) : Tm Γ C :=
  Powers.join (.app (dia t) one)
    (.app (arm t (singleM i)) (.app (arm t (others i)) two))

theorem excludes (t : Tm [] P) (i : Hue) (p : Conv (exclusive t i) one) :
    Conv (.app (arm t (singleM i)) two) one ∨ Conv (.app (arm t (others i)) two) one := by
  obtain ⟨a,b⟩ := (Powers.join_one _ _).mp p
  have d (m : Mask) : Branch.neutral (arm t m) :=
    (first t m).trans ((first _ _).symm.trans a)
  rcases Branch.propagate _ (d (singleM i)) with h|h
  · exact Or.inl (h two ⟨1,.refl _⟩)
  · have q := Branch.preserves _ (d (others i)) two ⟨1,.refl _⟩
    exact Or.inr ((h _ q).2 b)

end Matching.Adversary.Colours
