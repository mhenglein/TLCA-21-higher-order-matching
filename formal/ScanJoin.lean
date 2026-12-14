import Search

namespace Matching.Scan

abbrev O := Ty.atom 0
abbrev D := O ⇒ O
abbrev P := O ⇒ O ⇒ O

variable {Γ Δ : Ctx} {a : Ty}

def pair (x y : Tm Γ O) : Tm Γ O :=
  .app (.app (.con 2 : Tm Γ P) x) y

theorem pair_iff {x y u v : Tm Γ O} :
    Conv (pair x y) (pair u v) ↔ Conv x u ∧ Conv y v := by
  constructor
  · intro h
    have e : Code.app O (.app O (.con 2) (nf x)) (nf y) =
        .app O (.app O (.con 2) (nf u)) (nf v) := h.same_nf
    obtain ⟨_,p,q⟩ := Code.app.inj e
    exact ⟨conv_iff.mpr (Code.app.inj p).2.2,conv_iff.mpr q⟩
  · rintro ⟨h,k⟩
    exact .app (.app (.refl _) h) k

structure Row (a : Ty) where
  input : Tm [a] O
  goal : Tm [] O

/-- Keep both sides of each row together as an explicit binary subtree.
In the target, repeat the right side in the left position too. -/
def left : List (Row a) → Tm [a] O
  | [] => .con 0
  | r :: rs => pair (pair r.input (sub empty r.goal)) (left rs)

def right : List (Row a) → Tm [] O
  | [] => .con 0
  | r :: rs => pair (pair r.goal r.goal) (right rs)

def join (rs : List (Row a)) : Problem :=
  ⟨[a],O,left rs,right rs⟩

theorem closed (s : Sub Γ []) (v : Tm [] O) : sub s (sub empty v) = v := by
  rw [sub_sub,empty_unique (fun i => sub s (empty i)) vars,sub_id]

theorem rows (rs : List (Row a)) (s : Sub [a] []) :
    Solves (join rs) s ↔ ∀ r ∈ rs, Conv (sub s r.input) r.goal := by
  change Conv (sub s (left rs)) (right rs) ↔ _
  induction rs with
  | nil => exact ⟨(fun _ _ k => nomatch k),fun _ => .refl _⟩
  | cons r rs ih =>
    change Conv (pair (pair (sub s r.input) (sub s (sub empty r.goal))) (sub s (left rs)))
      (pair (pair r.goal r.goal) (right rs)) ↔ _
    rw [pair_iff,pair_iff,closed,ih]
    simp [Conv.refl]

theorem single (rs : List (Row a)) :
    Solvable (join rs) ↔ ∃ t : Tm [] a, ∀ r ∈ rs,
      Conv (sub (push t empty) r.input) r.goal := by
  constructor
  · rintro ⟨s,h⟩
    have e : @push [] [] a (s .vz) empty = @s := by
      funext _ i
      cases i with
      | vz => rfl
      | vs j => cases j
    exact ⟨s .vz,(rows _ _).mp (e.symm ▸ h)⟩
  · rintro ⟨t,h⟩
    exact ⟨_,(rows _ _).mpr h⟩

end Matching.Scan
