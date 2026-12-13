import PathLimits

namespace Matching.TargetTypes.Example
open Examples

abbrev H := (((B ⇒ B) ⇒ B) ⇒ B) ⇒ B
abbrev U := H ⇒ A ⇒ A ⇒ A
abbrev V := A ⇒ A ⇒ A

def goal : Tm [] (A ⇒ A) :=
  .lam (.app (.app (.con (a := V) 1) (.con 0)) (.var .vz))

def start (missing : Bool) : Problem where
  unknowns := [U,B]
  result := A ⇒ A
  lhs := .lam (.app (.app (.app (.var (.vs .vz)) (spare _ H))
    (.app (.con 5) (.var (.vs (.vs .vz)))))
    (if missing then .con 0 else .var .vz))
  rhs := goal

def small (missing : Bool) : Problem where
  unknowns := [V]
  result := A ⇒ A
  lhs := .lam (.app (.app (.var (.vs .vz)) (.con 2))
    (if missing then .con 0 else .var .vz))
  rhs := goal

theorem form (m : Bool) : restrict (start m) = small m := by cases m <;> rfl

theorem pure_goal (m : Bool) : Target (· = 0) (start m) := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro k e
  change k ∈ [(V,1),(A,0)] at e
  rcases List.mem_cons.mp e with rfl | h
  · exact ⟨rfl,rfl,rfl⟩
  · cases List.mem_singleton.mp h; rfl

def yes : Tm [] V := .lam (.lam (.app (.app (.con (a := V) 1) (.con 0)) (.var .vz)))

theorem answers (m : Bool) :
    Input (· = 0) (small m) ∧ (Solvable (start m) ↔ m = false) := by
  refine ⟨form m ▸ bound (pure_goal m),?_⟩
  rw [← equivalent,form]
  cases m
  · exact iff_of_true ⟨push yes empty,conv_iff.mpr rfl⟩ rfl
  · refine iff_of_false ?_ (Ne.symm Bool.false_ne_true)
    rintro ⟨σ,h⟩
    let model : Constants Cellular.Bits := fun a =>
      match a with
      | .arr (.atom _) (.arr (.atom _) (.atom _)) => fun _ _ z => z
      | a => fun _ => Cellular.zero a
    let e : Assignment Cellular.Bits [] := Cellular.raw Cellular.nil
    have k := h.semantic model e
    have q (z : Bool) : eval model e (σ .vz) false false = z := by
      have t := congrFun k z
      change eval model (extend (D := Cellular.Bits) (a := A) z e)
        (ren shift (σ .vz)) false false = z at t
      rw [eval_ren] at t
      exact t
    exact Bool.false_ne_true ((q false).symm.trans (q true))

def clash : Problem := ⟨[],A,.con 9,.con 0⟩

theorem needs_fresh :
    check (Matching.trim (symbols clash.rhs) clash.lhs) clash.rhs = true ∧
    check (restrict clash).lhs (restrict clash).rhs = false ∧ ¬ Solvable clash := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨σ,h⟩
  have z : Code.con 9 = Code.con 0 := h.same_nf
  cases z

end Matching.TargetTypes.Example
