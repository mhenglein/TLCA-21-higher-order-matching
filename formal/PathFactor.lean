import Reduction
import LastAtom

/-! Compression at a fixed intermediate type preserves factorization
    of a particular target, including the identity. -/
namespace Matching.PathWords
open Factor

variable {Γ : Ctx} {a b c : Ty} {p : Paths} {t : Tm [] (a ⇒ c)}

theorem computes (g : Tm [] (b ⇒ c)) (f : Tm [] (a ⇒ b)) (x : Obj a) :
    value (comp g f) x = value g (value f x) := evaluate _ _ _

theorem exact_output {s u : Tm [] (a ⇒ c)}
    (h : Conv s t) (k : Fits p c.result (nf t)) (e : Rel (a ⇒ c) p (value s) (value u)) :
    Conv u t := by
  have l : Fits p c.result (nf s) := h.same_nf.symm ▸ k
  have eq : nf s = nf u := (view _).1 _ _ _ e 0 l
  exact conv_iff.mpr (eq.symm.trans h.same_nf)

theorem insert {g : Tm [] (b ⇒ c)} {f : Tm [] (a ⇒ b)}
    (h : Conv (comp g f) t) (k : Fits p c.result (nf t)) :
    Conv (comp (comp g (maps b p).unpack) (comp (maps b p).pack f)) t := by
  have l : Rel (a ⇒ b) p (value f) (value f) := term f _ _ (by intro _ x; cases x)
  have r : Rel (b ⇒ c) p (value g) (value g) := term g _ _ (by intro _ x; cases x)
  apply exact_output h k
  rw [Rel] at l r ⊢
  intro q e x y m
  rw [computes,computes,computes,computes]
  apply r q e
  have z := shrink q c.result
  have u := z.trans e
  exact project _ _ _ (l _ u _ _ (lower m (shrink _ _))) u

theorem cancel {g : Tm [] (trim p b ⇒ c)} {f : Tm [] (a ⇒ trim p b)}
    (h : Conv (comp g f) t) :
    Conv (comp (comp g (maps b p).pack) (comp (maps b p).unpack f)) t := by
  apply Conv.trans _ h
  apply Parameter.sufficient
  change value _ = value _
  funext x
  erw [computes,computes,computes,computes]
  exact congrArg (value g) (section_value b p (value f x))

def Factors (t : Tm [] (a ⇒ c)) (b : Ty) :=
  ∃ (f : Tm [] (a ⇒ b)) (g : Tm [] (b ⇒ c)), Conv (comp g f) t

def tree (t : Tm [] (a ⇒ c)) := words c.result (nf t)

theorem factors_iff (t : Tm [] (a ⇒ c)) (b : Ty) :
    Factors t b ↔ Factors t (trim (tree t) b) := by
  constructor
  · rintro ⟨f,g,h⟩
    exact ⟨_,_,insert h (fits_words _ _)⟩
  · rintro ⟨f,g,h⟩
    exact ⟨_,_,cancel (b := b) (p := tree t) h⟩

theorem through_id (a b : Ty) : Retract a b ↔ Factors (ident a []) b := by
  rw [LastAtom.witnesses]
  exact exists_congr fun f => decoded f

def restrictTo (a b : Ty) := trim (tree (ident a [])) b

theorem retract_iff (a b : Ty) : Retract a b ↔ Retract a (restrictTo a b) :=
  (through_id a b).trans ((factors_iff (ident a []) b).trans (through_id _ _).symm)

end Matching.PathWords
