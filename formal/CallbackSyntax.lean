import CallbackSwitch

namespace Matching.Callback

def Interior (i m n : Nat) : (a : Ty) → Scene m n (Point a) → Prop
  | .atom j ⇒ .atom k, F => j = i → k = i →
      Track i (fun c r (x : Vector (n+1)) => run (F c r (fun t => x t.succ)) (x 0))
  | _, _ => True

variable {m n i : Nat} {Γ : Ctx} {a b : Ty} {e : Stage m n Γ}

theorem Tip.app {F : Scene m n (Point (a ⇒ b))} {S : Scene m n (Point a)}
    (v : Tip i m n (a ⇒ b) F) (g : Interior i m n a S) :
    Tip i m n b (fun c r x => ap (F c r x) (S c r x)) := by
  cases v with
  | tagged _ u _ => exact Tip.rigid u S
  | start q =>
    cases q with
    | outside _ s => exact Tip.rigid (fun _ _ _ => plain s) S
    | index p => exact .finish (Track.call (F := S) p (g rfl rfl))

theorem syntax_tip (t : Tm Γ a) (h : Head t) (q : Staged i e) :
    Tip i m n a (fun c r x => value c (e c r x) t) := by
  suffices ∀ g {Γ : Ctx} {a : Ty} {n : Nat} {e : Stage m n Γ} (t : Tm Γ a),
    sizeOf t ≤ g → Head t → Staged i e →
      Tip i m n a (fun c r x => value c (e c r x) t)
    from this _ _ (Nat.le_refl _) h q
  intro g
  induction g with
  | zero =>
    intro Γ a n e v u
    cases v <;> simp at u
  | succ g ih =>
    intro Γ a n e v u h q
    cases h with
    | var p => exact .start (q p)
    | con j => exact .start (.outside a (fun _ => .con j))
    | @app _ b _ f s hf l =>
      simp only [Tm.app.sizeOf_spec] at u
      refine (ih (e := e) f (by omega) hf q).app (S := fun c r x => value c (e c r x) s) ?_
      cases b with
      | atom => trivial
      | arr b k =>
        cases b with
        | arr => trivial
        | atom j =>
          cases k with
          | arr => trivial
          | atom k =>
            intro p y
            subst j; subst k
            cases l with
            | @lam _ _ _ t h =>
              cases h with
              | base h =>
                have z := ih (e := fun c r (x : Vector (n+1)) =>
                  extendBy (a := O i) (x 0) (e c r (fun t => x t.succ)))
                  t (by simp only [Tm.lam.sizeOf_spec] at u; omega) h q.enter
                have v := z.result
                have e' : (fun c r (x : Vector (n+1)) =>
                    run (value c (e c r (fun t => x t.succ)) (.lam t)) (x 0)) =
                    (fun c r (x : Vector (n+1)) => value c
                      (extendBy (a := O i) (x 0) (e c r (fun t => x t.succ))) t) := by
                  funext c r x
                  exact value_lam _ _ _
                exact (congrArg (Track i) e').mpr v

end Matching.Callback
