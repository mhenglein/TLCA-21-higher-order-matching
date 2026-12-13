import LocalCells

/-! Isolate the outer queries. This is the stretching step of
    Padovani's cellularization, using monotonicity at a single bit.
    For a monotone test F the value F(t) is unchanged on replacing t
    by the constant function with value F(t). -/
namespace Matching.Cellular

variable {Γ Δ Θ : Ctx} {a : Ty} {i k : Nat} {I Y : Type}

def Increasing (F : (Y → Bool) → Bool) :=
  ∀ u v, (∀ y, Imp (u y) (v y)) → Imp (F u) (F v)

theorem stretch {F : (Y → Bool) → Bool} (p : Increasing F) (u : Y → Bool) :
    F (fun _ => F u) = F u := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    cases e : F u with
    | true => rfl
    | false =>
      rw [e] at h
      have yes := p _ u (fun _ h => False.elim (Bool.false_ne_true h)) h
      exact e.symm.trans yes
  · intro h
    exact p _ _ (fun _ _ => h) h

abbrev Matrix (Γ Δ : Ctx) := Env Γ → Env Δ → Bool
abbrev Test (Γ Δ : Ctx) := Env Γ → (Env Δ → Bool) → Bool

def Separated (i : Nat) (Γ Δ : Ctx) (k : Nat) (u : Matrix Γ Δ) :=
  ∀ F : Test Γ Δ, (∀ e, Increasing (F e)) →
    (∀ v : Matrix Γ Δ, Local i Γ Δ (.atom i) k true v → Gen i Γ (fun e => F e (v e))) →
    Gen i Γ (fun e => F e (u e))

theorem simple {u : Matrix Γ Δ} (h : Local i Γ Δ (.atom i) k true u) :
    Separated i Γ Δ k u := fun _ _ p => p u h

theorem many (s : Small I) (F : Env Γ → (I → Env Δ → Bool) → Bool)
    (inc : ∀ e u v, (∀ j d, Imp (u j d) (v j d)) → Imp (F e u) (F e v))
    (done : ∀ v : I → Matrix Γ Δ, (∀ j, Local i Γ Δ (.atom i) k true (v j)) →
      Gen i Γ (fun e => F e (fun j => v j e)))
    (u : I → Matrix Γ Δ) (p : ∀ j, Separated i Γ Δ k (u j)) :
    Gen i Γ (fun e => F e (fun j => u j e)) := by
  classical
  obtain ⟨l,all⟩ := s
  suffices ∀ w : I → Matrix Γ Δ, (∀ j, Separated i Γ Δ k (w j)) →
      (∀ j, j ∉ l → Local i Γ Δ (.atom i) k true (w j)) →
      Gen i Γ (fun e => F e (fun j => w j e)) from
    this u p (fun j h => False.elim (h (all j)))
  clear all p u
  induction l with
  | nil => exact fun w _ h => done w (fun j => h j (List.not_mem_nil))
  | cons x l ih =>
    intro w z h
    let G : Test Γ Δ := fun e f => F e (fun j => if j = x then f else w j e)
    have eq : (fun e => F e (fun j => w j e)) = (fun e => G e (w x e)) := by
      funext e
      apply congrArg (F e)
      funext j
      split
      · next e => rw [e]
      · rfl
    rw [eq]
    apply z x G
    · intro e a b le
      apply inc
      intro j d
      split
      · exact le d
      · exact fun m => m
    · intro v b
      have r : (fun e => G e (v e)) =
          (fun e => F e (fun j => (if j = x then v else w j) e)) := by
        funext e
        apply congrArg (F e)
        funext j
        by_cases h : j = x <;> simp [h]
      rw [r]
      apply ih (fun j => if j = x then v else w j)
      · intro j; split
        · exact simple b
        · exact z j
      · intro j ne; split
        · exact b
        · next e => exact h j (by simp [e,ne])

theorem outer (s : Small I) (x : Var Γ a) {g : Recipe I [a] (.atom i)}
    (r : Kit i [a] (.atom i) (cap a) true g)
    (u : I → Matrix Γ Δ) (p : ∀ j, Separated i Γ Δ k (u j)) :
    Separated i Γ Δ k (fun e d => ask g (e x) (fun j => u j e d)) := by
  intro F inc done
  have c (j : I) := p j F inc done
  have b := Gen.node s x r c
  have eq (e : Env Γ) : F e (fun d => ask g (e x) (fun j => u j e d)) =
      F e (fun _ => ask g (e x) (fun j => F e (u j e))) := by
    rcases chooses r (e x) with ⟨v,h⟩ | ⟨j,h⟩
    · simp only [h]
    · simp only [h]
      exact (stretch (inc e) (u j e)).symm
  exact (congrArg (Gen i Γ) (funext eq)).mpr (done _ (ambient b))

theorem inner (s : Small I) (x : Var Δ a) (le : cap a ≤ k)
    {g : Recipe I [a] (.atom i)} (r : Kit i [a] (.atom i) (cap a) true g)
    (u : I → Matrix Γ Δ) (p : ∀ j, Separated i Γ Δ k (u j)) :
    Separated i Γ Δ k (fun e d => ask g (d x) (fun j => u j e d)) := by
  intro F inc done
  apply many s (fun e v => F e (fun d => ask g (d x) (fun j => v j d))) _ _ u p
  · exact fun e v w h => inc e _ _ (fun d => (chooses r (d x)).mono (fun j => h j d))
  · exact fun v h => done _ (combine s x le r v h)

def Split (Γ Δ Θ : Ctx) (f : Env Γ → Env Δ → Env Θ) :=
  ∀ {b} (x : Var Θ b), (∃ y : Var Γ b, ∀ e d, f e d x = e y) ∨
    (∃ y : Var Δ b, ∀ e d, f e d x = d y)

theorem separate {t : Signal Θ} (p : Gen i Θ t)
    {f : Env Γ → Env Δ → Env Θ} (h : Split Γ Δ Θ f) (le : Limited Δ k) :
    Separated i Γ Δ k (fun e d => t (f e d)) := by
  induction p with
  | dark => exact simple (unused _ _ _ _ _)
  | @node I s a x g r u _ ih =>
    rcases h x with ⟨y,v⟩ | ⟨y,v⟩
    · simp only [v]
      exact outer s y r _ ih
    · simp only [v]
      exact inner s y (le y) r _ ih

end Matching.Cellular
