import TargetAlphabet

/-! A blank discards its arguments and returns the marker of its
    result atom. Moving from a blank to any term can only fill holes
    in the observed output, even in a context that copies the term. -/
namespace Matching.Frontier
open TargetAlphabet

inductive Fills (j : Nat) : Code → Code → Prop where
  | hole (v : Code) : Fills j (.con j) v
  | same (v : Code) : Fills j v v
  | lam {t u} : Fills j t u → Fills j (.lam t) (.lam u)
  | app (a : Ty) {f g t u} : Fills j f g → Fills j t u →
      Fills j (.app a f t) (.app a g u)

def score (j : Nat) : Code → Nat
  | .con i => if i = j then 0 else 1
  | .var _ => 1
  | .lam t => score j t + 1
  | .app _ f t => score j f + score j t + 1

variable {j : Nat} {c d : Code} {Γ : Ctx} {a b : Ty} {K : Sig}

theorem increases (h : Fills j c d) :
    score j c ≤ score j d ∧ (score j c = score j d → c = d) := by
  induction h with
  | hole v =>
    cases v with
    | con i =>
      simp only [score,ite_eq_left,Nat.zero_le,true_and]
      split <;> simp_all
    | var | app | lam => simp [score]
  | same => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | lam h ih =>
    simp only [score,Code.lam.injEq]
    exact ⟨by omega,fun _ => ih.2 (by omega)⟩
  | app a h g l r =>
    simp only [score,Code.app.injEq]
    exact ⟨by omega,fun _ => ⟨trivial,l.2 (by omega),r.2 (by omega)⟩⟩

theorem strict (h : Fills j c d) (v : c ≠ d) : score j c < score j d :=
  Nat.lt_of_le_of_ne (increases h).1 (fun e => v ((increases h).2 e))

def Rel (j : Nat) : (a : Ty) → Obj a → Obj a → Prop
  | .atom _, x, y => ∀ n, Fills j (x n) (y n)
  | .arr a b, f, g => ∀ x y, Rel j a x y → Rel j b (f x) (g y)

theorem view (j : Nat) (a : Ty) :
    (∀ x y, Rel j a x y → ∀ n, Fills j ((bridge a).down x n) ((bridge a).down y n)) ∧
    (∀ s t : Spine, (∀ n, Fills j (s n) (t n)) →
      Rel j a ((bridge a).up s) ((bridge a).up t)) := by
  induction a with
  | atom => exact ⟨fun _ _ h => h,fun _ _ h => h⟩
  | arr a b ha hb =>
    constructor
    · intro f g h n
      rw [Rel] at h
      exact .lam (hb.1 _ _ (h _ _ (ha.2 (fun _ => .var n) _ (fun _ => .same _))) (n+1))
    · intro s t h
      rw [Rel]
      exact fun x y r => hb.2 (fun n => .app a (s n) ((bridge a).down x n))
        (fun n => .app a (t n) ((bridge a).down y n))
        (fun n => .app _ (h n) (ha.1 _ _ r n))

def Env (j : Nat) (e f : Assignment Tree Γ) :=
  ∀ {a} (x : Var Γ a), Rel j a (e x) (f x)

def Below (j : Nat) (t u : Tm Γ a) :=
  ∀ e f : Assignment Tree Γ, Env j e f → Rel j a (eval rigid e t) (eval rigid f u)

variable {t u : Tm Γ a} {f g : Tm Γ (a ⇒ b)}

theorem ap (h : Below j f g) (p : Below j t u) : Below j (.app f t) (.app g u) := by
  intro e d r
  have z := h e d r
  rw [Rel] at z
  exact z _ _ (p e d r)

theorem abstracted {t u : Tm (a :: Γ) b} (h : Below j t u) :
    Below j (.lam t) (.lam u) := by
  intro e d r
  rw [Rel]
  intro x y w
  apply h (extend x e) (extend y d)
  intro c i
  cases i with
  | vz => exact w
  | vs i => exact r i

theorem self (j : Nat) (t : Tm Γ a) : Below j t t := by
  induction t with
  | var x => exact fun _ _ h => h x
  | con i => exact fun _ _ _ => (view j _).2 (fun _ => .con i) _ (fun _ => .same _)
  | app _ _ p q => exact ap p q
  | lam _ p => exact abstracted p

theorem fill_stop (K : Sig) (a : Ty) (e : Assignment Tree Γ) (y : Obj a) :
    Rel (marker K) a (eval rigid e (stop K Γ a)) y := by
  induction a generalizing Γ with
  | atom => exact fun _ => .hole _
  | arr a b _ ih =>
    rw [Rel]
    exact fun x u _ => ih (extend x e) (y u)

theorem least (K : Sig) (t : Tm Γ a) : Below (marker K) (stop K Γ a) t :=
  fun e _ _ => fill_stop K _ e _

theorem compare_sub {σ τ : Sub Γ []}
    (h : ∀ {a} (i : Var Γ a), Below j (σ i) (τ i)) (t : Tm Γ b) :
    Fills j (nf (sub σ t)) (nf (sub τ t)) := by
  unfold nf
  rw [eval_sub,eval_sub]
  apply (view j _).1
  exact self j t _ _ (fun x => h x reflectVars reflectVars (by intro _ i; cases i))

end Matching.Frontier
