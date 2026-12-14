import CallbackSpine

/-! Exhaustion of the possible control paths of a syntactic host.
Free variables and constants are interpreted rigidly. No assumption
on their types or the size of the host is needed. -/
namespace Matching.Callback

variable {m n i : Nat} {Γ : Ctx}

theorem body_track (t : Tm Γ (H i n)) (l : Long t)
    (e : Stage m 0 Γ) (p : Staged i e) (ι : Fin n → Fin m) :
    Track i (fun c r x => host (value c (e c r x) t) (fun j => r (ι j))) := by
  induction n generalizing Γ with
  | zero =>
    have g : Head t := by cases l; assumption
    exact (syntax_tip t g p).result
  | succ n ih =>
    cases l with
    | lam l =>
      rename_i b
      let e' : Stage m 0 (K i :: Γ) := fun c r x =>
        extendBy (a := K i) (r (ι 0)) (e c r x)
      have q : Staged i e' := by
        intro _ j
        cases j with
        | vz => exact .index (ι 0)
        | vs j => exact p j
      have y := ih b l e' q (fun j => ι j.succ)
      have z : (fun c r x => host (i := i) (m := n+1) (value c (e c r x) (.lam b)) (fun j => r (ι j))) =
          (fun c r x => host (value c (e' c r x) b) (fun j => r (ι j.succ))) := by
        funext c r x
        change host (i := i) (m := n) (ap (value c (e c r x) (.lam b)) (r (ι 0))) (fun j => r (ι j.succ)) = _
        exact congrArg (fun f => host (i := i) (m := n) f (fun j => r (ι j.succ)))
          (value_lam (c := c) _ b _)
      exact (congrArg (Track i) z).mpr y

def pattern (t : Tm Γ (H i m)) : Scene m 0 Cell :=
  fun c r _ => host (value c (names c) t) r

theorem classify (t : Tm Γ (H i m)) : Track i (pattern t) := by
  obtain ⟨u,g,l,_⟩ := normal_exists t
  have e : pattern t = pattern u := by
    funext c r _
    rw [pattern,pattern,value_conv g]
  rw [e]
  exact body_track u l (fun c _ _ => names c)
    (fun j => .outside _ (fun _ => .var j.level)) id

end Matching.Callback
