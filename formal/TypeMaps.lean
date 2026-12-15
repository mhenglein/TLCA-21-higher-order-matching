import PathRelation
import Retraction

/-! A closed pair of maps for each type. Compression ignores an
    argument only where the observation words rule out its result. -/
namespace Matching.PathWords

variable {Γ : Ctx} {a b : Ty} {p q : Paths}

def lift (t : Tm [] a) : Tm Γ a := sub empty t
def value (t : Tm [] a) := eval rigid reflectVars t

theorem lifted (e : Assignment Tree Γ) (t : Tm [] a) : eval rigid e (lift t) = value t := by
  rw [lift,eval_sub,value]
  apply congrArg (fun f : Assignment Tree [] => eval rigid f t)
  funext _ x
  cases x

structure Maps (a : Ty) where
  shape : Ty
  pack : Tm [] (a ⇒ shape)
  unpack : Tm [] (shape ⇒ a)

def Maps.round (u : Maps a) (x : Obj a) : Obj a :=
  value u.unpack (value u.pack x)

def keep (u : Maps a) (v : Maps b) : Maps (a ⇒ b) where
  shape := u.shape ⇒ v.shape
  pack := .lam (.lam (.app (lift v.pack)
    (.app (.var (.vs .vz)) (.app (lift u.unpack) (.var .vz)))))
  unpack := .lam (.lam (.app (lift v.unpack)
    (.app (.var (.vs .vz)) (.app (lift u.pack) (.var .vz)))))

def omitArg (a : Ty) (v : Maps b) : Maps (a ⇒ b) where
  shape := v.shape
  pack := .lam (.app (lift v.pack) (.app (.var .vz) (lift (spare [] a))))
  unpack := .lam (.lam (.app (lift v.unpack) (.var (.vs .vz))))

theorem kept (u : Maps a) (v : Maps b) (f : Obj (a ⇒ b)) (x : Obj a) :
    (keep u v).round f x = v.round (f (u.round x)) := by
  unfold Maps.round value
  simp only [keep,eval,extend,lifted]
  rfl

theorem omitted (v : Maps b) (f : Obj (a ⇒ b)) (x : Obj a) :
    (omitArg a v).round f x = v.round (f (value (spare [] a))) := by
  unfold Maps.round value
  simp only [omitArg,eval,extend,lifted]
  rfl

def maps : (a : Ty) → Paths → Maps a
  | .atom i, _ => ⟨.atom i,ident _ [],ident _ []⟩
  | .arr a b, p =>
    if live (step p b.result) a.result
    then keep (maps a (step p b.result)) (maps b p)
    else omitArg a (maps b p)

def trim (p : Paths) (a : Ty) := (maps a p).shape

theorem arrow (p : Paths) (a b : Ty) :
    trim p (a ⇒ b) =
      if live (step p b.result) a.result
      then trim (step p b.result) a ⇒ trim p b
      else trim p b := by
  unfold trim
  rw [maps]
  split <;> rfl

theorem result (p : Paths) (a : Ty) : (trim p a).result = a.result := by
  induction a with
  | atom => rfl
  | arr a b _ h =>
    rw [arrow]
    split <;> exact h

theorem size (p : Paths) (a : Ty) : (trim p a).order ≤ a.order := by
  induction a generalizing p with
  | atom => exact Nat.le_refl _
  | arr a b l r =>
    rw [arrow,Ty.order]
    split
    · rw [Ty.order]
      have x := l (step p b.result)
      have y := r p
      omega
    · exact Nat.le_trans (r _) (Nat.le_max_right _ _)

theorem project (a : Ty) (x y : Obj a) (h : Rel a q x y) (d : Below q p) :
    Rel a q x ((maps a p).round y) := by
  induction a generalizing q p with
  | atom => exact h
  | arr a b l r =>
    rw [maps,Rel]
    rw [Rel] at h
    intro s le u v t
    have e := le.trans d
    have k := closer e b.result
    split
    · rw [kept]
      exact r _ _ (h s le _ _ (l _ _ t k)) e
    · next z =>
      rw [omitted]
      have w : live (step s b.result) a.result = false :=
        Bool.eq_false_iff.mpr (fun m => z (active k m))
      exact r _ _ (h s le _ _ (absent a w _ _)) e

theorem section_value (a : Ty) (p : Paths) (x : Obj (trim p a)) :
    value (maps a p).pack (value (maps a p).unpack x) = x := by
  induction a generalizing p with
  | atom => rfl
  | arr a b l r =>
    unfold trim at x
    revert x
    rw [maps]
    by_cases e : live (step p b.result) a.result = true
    · rw [ite_eq_left e]
      intro f
      funext y
      simp only [keep,value,eval,extend,lifted]
      exact Eq.trans (r p _) (congrArg f (l _ y))
    · rw [ite_eq_right e]
      intro z
      simp only [omitArg,value,eval,extend,lifted]
      exact r p z

theorem retract (a : Ty) (p : Paths) : Retract (trim p a) a := by
  let m := maps a p
  refine ⟨[],m.unpack,m.pack,conv_iff.mpr ?_⟩
  have h : value (composite m.pack m.unpack) = value (ident (trim p a) []) := by
    funext x
    simp only [composite,value,eval,eval_ren,shift,extend,ident]
    exact section_value a p x
  exact congrArg (fun v => (bridge _).down v 0) h

end Matching.PathWords
