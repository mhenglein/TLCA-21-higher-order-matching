import MeetGrid

/-! Reuse a row coordinate under a lambda. Before introducing the
binder, merge old positions of the same profile. A single renaming
restores the old variables at every label and every tested call. -/
namespace Matching.Meet

variable {I J S L : Type} {F : Frame} {K : Sig} {Γ : Ctx} {a b : Ty}
  {e : L → (I → S) → Assignment F.Base Γ} {X : L → S → F.Value a} {l : List I}

def ReadsAt (e : L → (I → S) → Assignment F.Base Γ)
    (X : L → S → F.Value a) (v : Var Γ a) (i : I) :=
  ∀ g t, e g t v = X g (t i)

def Occupied (e : L → (I → S) → Assignment F.Base Γ)
    (X : L → S → F.Value a) (i : I) := ∃ v, ReadsAt e X v i

def Simple (e : L → (I → S) → Assignment F.Base Γ)
    (X : L → S → F.Value a) (l : List I) :=
  ∀ {b} (v : Var Γ b),
    (∀ g t u, (∀ i, i ∉ l → t i = u i) → e g t v = e g u v) ∨
    ∃ p : b = a, ∃ i ∈ l, ReadsAt e X (p ▸ v) i

theorem shrink (P : J → (I → S) → Prop) (hp : ∀ j, Box (P j))
    (T : Table I) (W : Table J) (A : Table S)
    (l : List I) (nd : l.Nodup) (big : (flags W A).rows.length < l.length)
    (read : I → Prop) :
    ∃ f : I → I, (∀ j x, P j x → P j (fun k => x (f k))) ∧
      (∀ k, read k → read (f k)) ∧ (∀ k, k ∉ l → f k = k) ∧
      (∀ k, k ∈ l → f k ∈ l) ∧ ∃ i ∈ l, ∀ k, f k ≠ i := by
  classical
  let color := fun k => if k ∈ l then none else some k
  obtain ⟨f,idm,col,rd,bx,bd⟩ := collapse P hp T W A color read
  refine ⟨f,bx,rd,?_,?_,?_⟩
  · intro k h
    have w := col k
    simp only [color,ite_eq_right h] at w
    split at w
    · contradiction
    · exact Option.some.inj w
  · intro k h
    have w := col k
    simp [color,h] at w
    exact w
  · apply Classical.byContradiction
    intro no
    apply Nat.not_lt_of_ge (bd none l nd ?_) big
    intro i m
    refine ⟨ite_eq_left m,?_⟩
    apply Classical.byContradiction
    intro ne
    exact no ⟨i,m,fun k eq => ne (eq ▸ idm k)⟩

def Opens (X : L → S → F.Value a) (e : L → (I → S) → Assignment F.Base Γ)
    (K : Sig) (b : Ty) (l : List I) (P : J → (I → S) → Prop) (label : J → L)
    (input : J → S) (need : J → F.Value b → Prop) :=
  ∀ (f : I → I) (i : I), i ∈ l → (∀ k, f k ≠ i) →
    (∀ k, k ∉ l → f k = k) → (∀ k, k ∈ l → f k ∈ l) →
    ∃ w : Tm (a :: Γ) b, Uses K w ∧
      ∀ j (t : I → S), t i = input j → P j (fun k => t (f k)) →
        need j (eval F.interp
          (extend (X (label j) (t i)) (e (label j) (fun k => t (f k)))) w)

theorem rename_one (s : Simple e X l) {f : I → I}
    (off : ∀ k, k ∉ l → f k = k) (rd : ∀ k, Occupied e X k → Occupied e X (f k))
    (v : Var Γ b) : ∃ y : Var Γ b, ∀ g t, e g (fun k => t (f k)) v = e g t y := by
  rcases s v with u|⟨rfl,i,_,p⟩
  · exact ⟨v,fun g t => u g _ _ (fun i m => congrArg t (off i m))⟩
  · obtain ⟨y,hy⟩ := rd i ⟨v,p⟩
    exact ⟨y,fun g t => (p g _).trans (hy g t).symm⟩

theorem bind (s : Simple e X l) (P : J → (I → S) → Prop) (hp : ∀ j, Box (P j))
    (T : Table I) (W : Table J) (A : Table S) (nd : l.Nodup)
    (big : (flags W A).rows.length < l.length)
    (label : J → L) (input : J → S) (need : J → F.Value b → Prop)
    (r : Opens X e K b l P label input need) :
    ∃ t : Tm Γ (a ⇒ b), Uses K t ∧ ∀ j u, P j u →
      need j (eval F.interp (e (label j) u) t (X (label j) (input j))) := by
  obtain ⟨f,ok,rd,off,on,i,m,away⟩ := shrink P hp T W A l nd big (Occupied e X)
  obtain ⟨w,uses,body⟩ := r f i m away off on
  let τ : Ren Γ Γ := fun x => Classical.choose (rename_one s off rd x)
  refine ⟨.lam (ren (rlift τ) w),Samples.rename_uses w uses _,?_⟩
  intro j u g
  let t := fun k => if T.eq k i then input j else u k
  have ti : t i = input j := ite_eq_left ((T.correct i i).mpr rfl)
  have tf : (fun k => t (f k)) = (fun k => u (f k)) :=
    funext (fun k => ite_eq_right (fun a => away k ((T.correct _ _).mp a)))
  have goal := body j t ti (tf.symm ▸ ok j u g)
  rw [ti,tf] at goal
  let V : Assignment F.Base (a :: Γ) := extend (X (label j) (input j)) (e (label j) u)
  change need j (eval F.interp V (ren (rlift τ) w))
  rw [eval_ren]
  have same : (fun {_} x => V (rlift τ x) : Assignment F.Base (a :: Γ)) =
      (extend (X (label j) (input j)) (e (label j) (fun k => u (f k))) :
        Assignment F.Base (a :: Γ)) := by
    funext _ x
    cases x with
    | vz => rfl
    | vs y => exact (Classical.choose_spec (rename_one s off rd y) _ _).symm
  rw [same]
  exact goal

end Matching.Meet
