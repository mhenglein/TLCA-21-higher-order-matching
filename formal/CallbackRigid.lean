import CallbackFixed

/-! At a rigid application give one more edit to the entire call.
All the arguments may have arbitrary order. -/
namespace Matching.Callback

open Ground (expense)
open CompleteHead (Clean Rate Rates mass charge)

def Bright (t : Tm Γ a) := ∀ e : Rates Γ, 0 < mass a (charge e t)

def Rigid (A : Sig) (M : Nat) (B : Labels Γ) (t : Tm Γ a) :=
  ∃ n, ∃ X : Batch Γ a, Edits A B false n t X ∧
    (∃ q : Bool, expense t ≤ (n + q.toNat)*M ∧ (q = true → Bright t) ∧
      ∀ d (e : Env Γ), Input B d e → ∃ z : Measure,
        (∀ k, readings e X k = up a false (z k)) ∧ Paid z ∧ (q = true → Slack z))

variable {Γ : Ctx} {a b : Ty} {M i n : Nat} {B : Labels Γ} {A : Sig}
  {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} {z w : Measure} {e : Env Γ}

theorem positive_toll (a : Ty) (v : Rate a) (n : Nat) :
    mass a (CompleteHead.toll n a v) = mass a v + n := by
  induction a with
  | atom => rfl
  | arr _ _ _ ih => exact ih _

theorem bright_app (f : Tm Γ (a ⇒ b)) (t : Tm Γ a) : Bright (.app f t) := by
  intro d
  rw [charge,CompleteHead.ap,positive_toll]
  omega

theorem attach_paid (h : Paid z) (q : Paid w) (a : Ty) :
    Paid (fun j => attach false a (z j) (w j)) ∧ Slack (fun j => attach false a (z j) (w j)) := by
  have g := Sensitive.pair h q (h := fun j => attach false a (z j) (w j))
    (fun _ l t => congr (congrArg (attach false a) l) t)
  exact ⟨g.more (Nat.le_of_lt (Shape.app_strict _ _ _)),Slack.of_lt g (Shape.app_strict _ _ _)⟩

theorem Rigid.start (p : Clean A false t) (l : expense t = 0)
    (u : ∀ d (e : Env Γ), Input B d e → ∃ x, value false e t = up a false x) :
    Rigid A M B t := by
  refine ⟨_,_,Edits.same p B,false,by rw [l]; exact Nat.zero_le _,(by intro q; cases q),?_⟩
  intro d e h
  obtain ⟨x,v⟩ := u d e h
  exact ⟨fun _ => x,fun _ => v,(safe_const (E := []) _).2,by intro q; cases q⟩

theorem Rigid.step (p : Rigid A M B f) (u : Path A M B t) (g : blockFee a ≤ M) :
    Rigid A M B (.app f t) := by
  obtain ⟨n,F,h,q,c,_,r⟩ := p
  obtain ⟨k,X,v,s,l⟩ := u
  have q1 : q.toNat ≤ 1 := by cases q <;> decide
  rcases Nat.le_total k n with m | m
  · refine ⟨_,_,h.left v.original,true,Nat.max_le.mpr ⟨?_,?_⟩,fun _ => bright_app _ _,?_⟩
    · exact Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.add_le_add_left q1 _))
    · rw [Bool.toNat_true,Nat.succ_mul]
      exact Nat.le_trans l (Nat.add_le_add (Nat.mul_le_mul_right _ m) g)
    · intro d e y
      obtain ⟨z,b,p,_⟩ := r d e y
      have t' := (safe_const (E := []) (down a (value false e t))).2
      have w := attach_paid p t' a
      refine ⟨_,?_,w.1,fun _ => w.2⟩
      intro j
      exact congrArg (fun v => ap v (value false e t)) (b j)
  · refine ⟨_,_,v.right h.original,true,Nat.max_le.mpr ⟨?_,?_⟩,fun _ => bright_app _ _,?_⟩
    · exact Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.add_le_add m q1))
    · rw [Bool.toNat_true,Nat.succ_mul]
      exact Nat.le_trans l (Nat.add_le_add_left g _)
    · intro d e y
      obtain ⟨z,b,_,_⟩ := r d e y
      have eq : value false e f = up _ false (z none) :=
        (congrArg (value false e) h.start.symm).trans (b none)
      have w := attach_paid (safe_const (E := []) (z none)).2 (s d e y).2 a
      refine ⟨_,?_,w.1,fun _ => w.2⟩
      intro j
      exact congrArg (fun v => ap v (value false e (X j))) eq

end Matching.Callback
