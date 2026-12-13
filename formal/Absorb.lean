import Watch
import AllTests

/-! A repeated call can be removed before solving, for targets where
    the result atom of the call does not recur on a branch. -/
namespace Matching.Focus

abbrev D (b : Ty) (i : Nat) := b ⇒ .atom i
abbrev R (b : Ty) (i : Nat) := D b i ⇒ .atom i
abbrev H (b : Ty) (i : Nat) := R b i ⇒ .atom i

variable {w : Watch} {a b : Ty} {i : Nat} {Γ : Ctx}

theorem absorb (k l : Obj (R b w.atom)) (x y : Obj (D b w.atom))
    (p : Rel w (R b w.atom) k l) (h : Rel w (D b w.atom) x y) :
    Rel w (.atom w.atom) (k (fun _ => k x)) (l y) ∧
    Rel w (.atom w.atom) (k x) (l (fun _ => l y)) := by
  rw [Rel] at p
  have z := bit.mp (p x y h)
  constructor
  · by_cases u : Hit w (k x)
    · exact bit.mpr (fun _ => z u)
    · apply p
      exact fun _ _ _ => bit.mpr (fun q => False.elim (u q))
  · by_cases v : Hit w (l y)
    · apply p
      exact fun _ _ _ => bit.mpr (fun _ => v)
    · exact bit.mpr (fun q => False.elim (v (z q)))

/-- The argument x can itself mention the bound function. -/
def direct (x : Tm (R b i :: Γ) (D b i)) : Tm Γ (H b i) :=
  .lam (.app (.var .vz) x)

def nested (x : Tm (R b i :: Γ) (D b i)) : Tm Γ (H b i) :=
  .lam (.app (.var .vz) (.lam (ren shift (.app (.var .vz) x))))

theorem loop (x : Tm (R b i :: Γ) (D b i)) (e : Assignment Tree Γ)
    (k : Obj (R b i)) :
    eval rigid e (nested x) k = k (fun _ => k (eval rigid (extend k e) x)) := by
  change k (fun u => eval rigid (extend u (extend k e))
    (ren shift (.app (.var .vz) x))) = _
  congr 1
  funext u
  rw [eval_ren]
  rfl

theorem rewrite (x : Tm (R b i :: Γ) (D b i)) :
    Compare i (nested x) (direct x) ∧ Compare i (direct x) (nested x) := by
  constructor
  · intro w e ok f g p
    subst i
    rw [Rel]
    intro k l h
    rw [loop]
    exact (absorb k l _ _ h (term ok x _ _ (add p h))).1
  · intro w e ok f g p
    subst i
    rw [Rel]
    intro k l h
    rw [loop]
    exact (absorb k l _ _ h (term ok x _ _ (add p h))).2

def problem (v : Tm Γ a) (t : Tm [] a) : Problem := ⟨Γ,a,v,t⟩

theorem transfer {v u : Tm Γ a} {t : Tm [] a} (p : Compare i v u)
    (s : Safe i a (nf t)) (σ : Sub Γ []) (h : Solves (problem v t) σ) :
    Solves (problem u t) σ := by
  have z : nf (sub σ v) = nf t := Conv.same_nf h
  have q := ground _ _ (closed v u p σ) (z.symm ▸ s)
  exact conv_iff.mpr (q.symm.trans z)

theorem preserves (x : Tm (R b i :: Γ) (D b i)) (f : Tm Γ (H b i ⇒ a))
    (t : Tm [] a) (s : Safe i a (nf t)) (σ : Sub Γ []) :
    Solves (problem (.app f (nested x)) t) σ ↔ Solves (problem (.app f (direct x)) t) σ :=
  ⟨transfer (applied (rewrite x).1 f) s σ,transfer (applied (rewrite x).2 f) s σ⟩

theorem equivalent (x : Tm (R b i :: Γ) (D b i)) (f : Tm Γ (H b i ⇒ a))
    (t : Tm [] a) (s : Safe i a (nf t)) :
    Solvable (problem (.app f (nested x)) t) ↔ Solvable (problem (.app f (direct x)) t) :=
  ⟨fun ⟨σ,h⟩ => ⟨σ,(preserves x f t s σ).mp h⟩,
    fun ⟨σ,h⟩ => ⟨σ,(preserves x f t s σ).mpr h⟩⟩

end Matching.Focus
