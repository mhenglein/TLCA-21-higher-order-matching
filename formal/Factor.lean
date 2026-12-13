import Project

/-! Factor a given map through an open argument. The distinguished
    final unknown may not occur in that argument. A left inverse
    after a change of constants suffices for a reduction to identity. -/
namespace Matching.Factor

open Relabel
variable {Γ : Ctx} {a b c d : Ty}

def comp (g : Tm Γ (b ⇒ c)) (f : Tm Γ (a ⇒ b)) : Tm Γ (a ⇒ c) :=
  .lam (.app (ren shift g) (.app (ren shift f) (.var .vz)))

def task (t : Tm Γ (a ⇒ b)) (r : Tm [] (a ⇒ c)) : Problem :=
  ⟨(b ⇒ c) :: Γ,a ⇒ c,comp (.var .vz) (ren shift t),r⟩

theorem factor (t : Tm Γ (a ⇒ b)) (r : Tm [] (a ⇒ c)) :
    Solvable (task t r) ↔ ∃ (σ : Sub Γ []) (g : Tm [] (b ⇒ c)),
      Conv (comp g (sub σ t)) r := by
  have e (σ : Sub ((b ⇒ c) :: Γ) []) :
      sub σ (task t r).lhs = comp (σ .vz) (sub (fun i => σ (.vs i)) t) := by
    simp only [task,comp,sub,sub_ren,ren_sub,slift,shift]
  constructor
  · rintro ⟨σ,h⟩
    change Conv (sub σ (task t r).lhs) r at h
    erw [e σ] at h
    exact ⟨_,_,h⟩
  · rintro ⟨σ,g,h⟩
    refine ⟨push g σ,?_⟩
    change Conv (sub (push g σ) (task t r).lhs) r
    rw [e]; exact h

theorem evaluate (g : Tm [] (b ⇒ c)) (f : Tm [] (a ⇒ b)) (x : Obj a) :
    eval rigid reflectVars (comp g f) x =
      eval rigid reflectVars g (eval rigid reflectVars f x) := by
  simp only [comp,eval,eval_ren,extend,shift]

theorem after {f : Tm [] (a ⇒ b)} {g : Tm [] (b ⇒ c)}
    {r : Tm [] (a ⇒ c)} (e : Conv (comp g f) r) (h : Tm [] (c ⇒ d)) :
    Conv (comp (comp h g) f) (comp h r) := by
  apply conv_iff.mpr
  have q : eval rigid reflectVars (comp (comp h g) f) =
      eval rigid reflectVars (comp h r) := by
    funext x
    rw [evaluate,evaluate,evaluate,← e.semantic rigid reflectVars,evaluate]
  rw [nf,nf,q]

theorem combine {t : Tm Γ (a ⇒ b)} {r : Tm [] (a ⇒ c)} {u : Tm [] (a ⇒ d)}
    (h : Solvable (task t r)) (g : Tm [] (c ⇒ d)) (e : Conv (comp g r) u) :
    Solvable (task t u) := by
  obtain ⟨σ,v,m⟩ := (factor t r).mp h
  exact (factor t u).mpr ⟨σ,comp g v,(after m g).trans e⟩

theorem invert {t : Tm Γ (a ⇒ b)} {r : Tm [] (a ⇒ c)}
    (h : Solvable (task t (ident a []))) : Solvable (task t r) := by
  refine combine h r ?_
  have q : eval rigid reflectVars (comp r (ident a [])) = eval rigid reflectVars r := by
    funext x
    rw [evaluate]; rfl
  apply conv_iff.mpr
  rw [nf,q]; rfl

theorem transfer {t : Tm Γ (a ⇒ b)} {r : Tm [] (a ⇒ c)}
    {F : Image} (e : Conv (map F t) t) (h : Solvable (task t r)) :
    Solvable (task t (map F r)) := by
  obtain ⟨σ,g,m⟩ := (factor t r).mp h
  have q := respects F m
  simp only [comp,map,rename,replace] at q
  apply (factor t _).mpr
  refine ⟨(fun x => map F (σ x)),map F g,?_⟩
  have l := e.symm.subst (fun x => map F (σ x))
  exact (Conv.lam (Conv.app (.refl _) (Conv.app (l.rename shift) (.refl _)))).trans q

def decoder (v : Tm [] (a ⇒ c)) := task v (ident a [])

theorem decoded (v : Tm [] (a ⇒ c)) :
    Solvable (decoder v) ↔ ∃ k : Tm [] (c ⇒ a), Conv (comp k v) (ident a []) := by
  rw [decoder,factor]
  constructor
  · rintro ⟨σ,k,e⟩
    rw [empty_unique σ vars,sub_id] at e
    exact ⟨k,e⟩
  · rintro ⟨k,e⟩
    exact ⟨vars,k,by rw [sub_id]; exact e⟩

theorem reduction {t : Tm Γ (a ⇒ b)} {r : Tm [] (a ⇒ c)}
    {F : Image} (e : Conv (map F t) t) (h : Solvable (decoder (map F r))) :
    Solvable (task t r) ↔ Solvable (task t (ident a [])) := by
  obtain ⟨k,q⟩ := (decoded _).mp h
  exact ⟨fun s => combine (transfer e s) k q,invert⟩

theorem retract {r : Tm [] (a ⇒ c)} (b : Ty) (F : Image)
    (h : Solvable (decoder (map F r))) :
    Solvable (task (.var (.vz : Var [a ⇒ b] (a ⇒ b))) r) ↔ Retract a b :=
  (reduction (.refl _) h).trans (retract_iff a b).symm

variable {i : Nat}

def accepts (t : Tm Γ (.atom i ⇒ b)) (r : Tm [] (.atom i ⇒ c)) (F : Image) :=
  check (map F t) t && Cellular.solve (decoder (map F r))

def solve (t : Tm Γ (.atom i ⇒ b)) := Cellular.solve (task t (ident (.atom i) []))

theorem decision {t : Tm Γ (.atom i ⇒ b)} {r : Tm [] (.atom i ⇒ c)}
    {F : Image} (e : accepts t r F = true) : solve t = true ↔ Solvable (task t r) := by
  obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp e
  exact (Cellular.leaf_decision rfl).trans (reduction (check_iff.mp p)
    ((Cellular.leaf_decision rfl).mp q)).symm

end Matching.Factor
