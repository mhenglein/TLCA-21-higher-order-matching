import GroupLift

/-! Local expressions are closed under application. One monotone test
can replace any finite collection of new holes by local expressions. -/
namespace Matching.Group

variable {P : Arena} {I J X : Type} {Γ : Ctx} {a b : Ty}
  {r : X → Obs P} {S : Rel X}

theorem Local.ap {f : X → Env P Γ → D P (a ⇒ b)} {v : X → Env P Γ → D P a}
    (p : Local r S f) (q : Local r S v) :
    Local r S (fun x d => Group.ap (f x d) (v x d)) := by
  obtain ⟨I,s,u,e,T,l⟩ := p
  obtain ⟨J,t,w,g,V,m⟩ := q
  refine ⟨I ⊕ J,s.sum t,fun x => Sum.elim (u x) (w x),?_,.app (T.map .inl) (V.map .inr),?_⟩
  · rintro (i|j)
    · exact e i
    · exact g j
  · intro x d
    simp only [l,m,Expr.run,Expr.remap]
    rfl

theorem local_var (j : Var Γ a) : Local r S (fun _ (e : Env P Γ) => e j) :=
  ⟨Empty,emptyFew,_,zeroTape _ _,.localVar j,fun _ _ => rfl⟩

theorem local_closed (t : Expr P I [] a) {v : X → Env P Γ → Tape P I}
    (s : ∀ j, Local r S (fun x d => v x d j)) :
    Local r S (fun x d => t.closed (v x d)) := by
  induction t with
  | hole j => exact s j
  | localVar j => cases j
  | atom u p => exact ⟨Empty,emptyFew,_,zeroTape _ _,.atom u p,fun _ _ => rfl⟩
  | app _ _ l q => exact l.ap q

def Enough (r : X → Obs P) (S : Rel X) (v : X → Env P Γ → Tape P I) (j : I) :=
  extendRel r S Γ (fun y => Hit (r y.1) (v y.1 y.2 j))

theorem enough_local {v : X → Env P Γ → Tape P I} {j : I}
    (p : Local r S (fun x d => v x d j)) : Enough r S v j := fun _ _ done => done _ p

theorem many (s : Few I) (F : X → (Env P Γ → Tape P I) → Prop)
    (inc : ∀ x u v, (∀ d j, Hit (r x) (u d j) → Hit (r x) (v d j)) → F x u → F x v)
    (done : ∀ w : X → Env P Γ → Tape P I, (∀ j, Local r S (fun x d => w x d j)) →
      S (fun x => F x (w x)))
    (u : X → Env P Γ → Tape P I) (ok : ∀ j, Enough r S u j) : S (fun x => F x (u x)) := by
  classical
  obtain ⟨l,p⟩ := s
  suffices ∀ w : X → Env P Γ → Tape P I, (∀ j, Enough r S w j) →
      (∀ j, j ∉ l → Local r S (fun x d => w x d j)) →
      S (fun x => F x (w x)) from this u ok (fun j q => (q (p j)).elim)
  clear p u ok
  induction l with
  | nil => exact fun w _ g => done w (fun j => g j (by simp))
  | cons i l ih =>
    intro w z h
    let G : Tester P X Γ := fun x f =>
      F x (fun d j => if j = i then light (r x) (f d) else w x d j)
    have rising (x) : Rising (G x) := by
      intro v t a
      apply inc
      intro d j
      by_cases e : j = i
      · simp only [ite_eq_left e,lit]; exact a d
      · simp [e]
    have same (x) (v : Env P Γ → Tape P I)
        (a : ∀ d j, j ≠ i → v d j = w x d j) :
        F x v = G x (fun d => Hit (r x) (v d i)) := by
      apply propext
      constructor
      · apply inc
        intro d j
        by_cases e : j = i
        · subst j; simp [lit]
        · simp [e,a d j e]
      · apply inc
        intro d j
        by_cases e : j = i
        · subst j; simp [lit]
        · simp [e,a d j e]
    have aim := funext (fun x => same x (w x) (fun _ _ _ => rfl))
    rw [aim]
    apply z i G rising
    intro v q
    let w' : X → Env P Γ → Tape P I := fun x d j => if j = i then v x d else w x d j
    have eq : (fun x => F x (w' x)) = fun x => G x (fun d => Hit (r x) (v x d)) := by
      funext x
      rw [same x (w' x) (by intro d j e; simp [w',e])]
      simp only [w',ite_true]
    rw [← eq]
    apply ih
    · intro j
      by_cases e : j = i
      · subst j
        apply enough_local
        simpa only [w',ite_true] using q
      · simpa only [Enough,w',ite_eq_right e] using z j
    · intro j m
      by_cases e : j = i
      · subst j; simpa only [w',ite_true] using q
      · simpa only [w',ite_eq_right e] using h j (by simp [e,m])

end Matching.Group
