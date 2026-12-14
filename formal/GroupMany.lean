import GroupLocal

/-! Every generic local variable passes the tests over the extended
relation. Each new hole is tested on the whole local assignment. -/
namespace Matching.Group

variable {P : Arena} {I X : Type} {Γ : Ctx} {a : Ty}
  {r : X → Obs P} {S : Rel X}

theorem local_system (a : Ty) (few : Few I) (v : X → Env P Γ → Tape P I → D P a)
    (inc : ∀ x d s t, (∀ j, Hit (r x) (s j) → Hit (r x) (t j)) →
      Le (r x) (v x d s) (v x d t))
    (base : ∀ u : X → Env P Γ → Tape P I, (∀ j, Local r S (fun x d => u x d j)) →
      Local r S (fun x d => v x d (u x d)))
    (u : X × Env P Γ → Tape P I) (p : Ok (pull r Γ) (extendRel r S Γ) u) :
    Good (pull r Γ) (extendRel r S Γ) a (fun z => v z.1 z.2 (u z)) := by
  induction a generalizing I with
  | atom j =>
    intro eq f y done
    subst j
    let F := fun x (w : Env P Γ → Tape P I) => f x (fun d => Hit (r x) (v x d (w d)))
    exact many few F (fun x s t h =>
      y x _ _ (fun d => move (inc x d _ _ (h d)))) (fun w l => done _ (base w l))
        (fun x d => u (x,d)) p
  | arr b c _ ih =>
    rintro z ⟨J,t,w,g,T,eq⟩
    have k : z = fun x => T.closed (w x) := funext eq
    subst z
    let V := fun x d (l : Tape P (I ⊕ J)) =>
      ap (v x d (fun i => l (.inl i))) (T.closed (fun j => l (.inr j)))
    refine ih (I := I ⊕ J) (few.sum t) V ?_ ?_ (fun y => Sum.elim (u y) (w y)) ?_
    · intro x d s t h
      exact apply_le (inc x d _ _ (fun i => h (.inl i)))
        (T.mono (fun j => ground.mpr (fun _ => h (.inr j))) (fun i => nomatch i))
    · intro l q
      exact (base (fun x d i => l x d (.inl i)) (fun i => q (.inl i))).ap
        (local_closed T (v := fun x d j => l x d (.inr j)) (fun j => q (.inr j)))
    · rintro (i|j)
      · exact p i
      · exact g j

theorem generic (j : Var Γ a) :
    Good (pull r Γ) (extendRel r S Γ) a (fun z => z.2 j) :=
  local_system a emptyFew (fun _ d _ => d j) (fun _ _ _ _ _ => refl _ _)
    (fun _ _ => local_var j) _ (zeroTape _ _)

end Matching.Group
