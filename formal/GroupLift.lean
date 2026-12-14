import GroupTest

/-! A relation on observations extended through a local context.
At higher types the basic tests use expressions with ground holes.
The relation on predicates need not be closed under unions. -/
namespace Matching.Group

variable {P : Arena} {I X : Type} {Γ : Ctx} {a : Ty}

abbrev Rel (X : Type) := (X → Prop) → Prop

def Ok (r : X → Obs P) (S : Rel X) (u : X → Tape P I) :=
  ∀ i, S (fun x => Hit (r x) (u x i))

def Template (r : X → Obs P) (S : Rel X) (v : X → D P a) :=
  ∃ (I : Type) (_ : Few I) (u : X → Tape P I) (_ : Ok r S u)
    (t : Expr P I [] a), ∀ x, v x = t.closed (u x)

def Good (r : X → Obs P) (S : Rel X) : (a : Ty) → (X → D P a) → Prop
  | .atom j, z => j = P.i → S (fun x => Hit (r x) (z x))
  | .arr b c, f => ∀ z : X → D P b, Template r S z → Good r S c (fun x => ap (f x) (z x))

def Local (r : X → Obs P) (S : Rel X) (v : X → Env P Γ → D P a) :=
  ∃ (I : Type) (_ : Few I) (u : X → Tape P I) (_ : Ok r S u)
    (t : Expr P I Γ a), ∀ x d, v x d = t.run (u x) d

abbrev Tester (P : Arena) (X : Type) (Γ : Ctx) :=
  X → (Env P Γ → Prop) → Prop

def Accepts (r : X → Obs P) (S : Rel X) (f : Tester P X Γ) :=
  ∀ v : X → Env P Γ → D P (O P), Local r S v →
    S (fun x => f x (fun d => Hit (r x) (v x d)))

def extendRel (r : X → Obs P) (S : Rel X) (Γ : Ctx) : Rel (X × Env P Γ) :=
  fun p => ∀ f : Tester P X Γ, (∀ x, Rising (f x)) → Accepts r S f →
    S (fun x => f x (fun d => p (x,d)))

def pull (r : X → Obs P) (Γ : Ctx) : X × Env P Γ → Obs P := fun z => r z.1

theorem emptyFew : Few Empty := ⟨[],fun j => nomatch j⟩

theorem zeroTape (r : X → Obs P) (S : Rel X) :
    Ok r S (I := Empty) (fun _ i => nomatch i) := fun i => nomatch i

theorem oneHole {r : X → Obs P} {S : Rel X} {v : X → D P (O P)}
    (h : S (fun x => Hit (r x) (v x))) : Local (Γ := Γ) r S (fun x _ => v x) :=
  ⟨Unit,⟨[()],fun _ => List.mem_singleton.mpr rfl⟩,fun x _ => v x,fun _ => h,
    .hole (),fun _ _ => rfl⟩

theorem single {r : X → Obs P} {S : Rel X} {v : X → D P (O P)}
    (h : S (fun x => Hit (r x) (v x))) : Template r S v :=
  ⟨Unit,⟨[()],fun _ => List.mem_singleton.mpr rfl⟩,fun x _ => v x,fun _ => h,
    .hole (),fun _ => rfl⟩

def Respect (r : Obs P) (f : Tape P I → D P a) :=
  (∀ s t, (∀ j, Hit r (s j) → Hit r (t j)) → Le r (f s) (f t)) ∧
  (∀ s t u, (∀ j, s j = t j ∨ s j = u j) → Trio r (f s) (f t) (f u))

variable {r : X → Obs P} {S : Rel X}

theorem system (a : Ty) (few : Few I) (v : X → Tape P I → D P a)
    (shape : ∀ x, Respect (r x) (v x))
    (base : ∀ u : X → Tape P I, Ok r S u → Good r S a (fun x => v x (u x)))
    (u : X × Env P Γ → Tape P I) (p : Ok (pull r Γ) (extendRel r S Γ) u) :
    Good (pull r Γ) (extendRel r S Γ) a (fun z => v z.1 (u z)) := by
  induction a generalizing I with
  | atom j =>
    intro eq f inc done
    subst j
    let w := fun x i => light (r x) (f x (fun d => Hit (r x) (u (x,d) i)))
    have hw : Ok r S w := by
      intro i
      have g := p i f inc done
      simpa only [w,lit,pull] using g
    have q := done _ (oneHole (Γ := Γ) (base w hw rfl))
    have e (x) : Selects (r x) (fun t => Hit (r x) (v x t)) :=
      select _ _ few (fun _ _ h => move ((shape x).1 _ _ h))
        (fun _ _ _ h => ((shape x).2 _ _ _ h (r x).slot).1)
    have z := funext (fun x => propext (send (e x) (inc x) (fun d => u (x,d))))
    exact (congrArg S z).mpr q
  | arr b c _ ih =>
    rintro z ⟨J,t,w,g,T,eq⟩
    have k : z = fun x => T.closed (w x) := funext eq
    subst z
    let V := fun x (l : Tape P (I ⊕ J)) =>
      ap (v x (fun i => l (.inl i))) (T.closed (fun j => l (.inr j)))
    refine ih (I := I ⊕ J) (few.sum t) V ?_ ?_ (fun y => Sum.elim (u y) (w y)) ?_
    · intro x
      constructor
      · intro s t h
        exact apply_le ((shape x).1 _ _ (fun i => h (.inl i)))
          (T.mono (fun j => ground.mpr (fun _ => h (.inr j))) (fun i => nomatch i))
      · intro s t l h
        exact (shape x).2 _ _ _ (fun i => h (.inl i)) _ _ _
          (T.trio _ (fun j => h (.inr j)))
    · intro l y
      exact base (fun x i => l x (.inl i)) (fun i => y (.inl i)) _
        ⟨J,t,fun x j => l x (.inr j),fun j => y (.inr j),T,fun _ => rfl⟩
    · rintro (i|j)
      · exact p i
      · exact g j

theorem lift {v : X → D P a} (h : Good r S a v) (Γ : Ctx) :
    Good (pull r Γ) (extendRel r S Γ) a (fun z => v z.1) :=
  system a emptyFew (fun x _ => v x)
    (fun _ => ⟨fun _ _ _ => refl _ _,fun _ _ _ _ => same _ _⟩)
    (fun _ _ => h) _ (zeroTape _ _)

end Matching.Group
