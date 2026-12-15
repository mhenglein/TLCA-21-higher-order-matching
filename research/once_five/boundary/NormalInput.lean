import RigidChecks
import RigidSites
import Neutral

/-! Pure inputs remain pure after normalization. Count the maximum
order of every subterm separately from the order of the unknown. -/
namespace Matching.OnceSix.Boundary
open Exposure (normal correct)
open OnceFive (count)
open OnceFive.Tests (top)
variable {Γ : Ctx} {a b T : Ty} {n : Nat}

def Silent : Code → Prop
  | .var _ => True
  | .con _ => False
  | .app _ f t => Silent f ∧ Silent t
  | .lam t => Silent t

def Pure : (a : Ty) → Obj a → Prop
  | .atom _, s => ∀ i, Silent (s i)
  | a ⇒ b, f => ∀ x, Pure a x → Pure b (f x)

theorem pure_bridge (a : Ty) :
    (∀ v, Pure a v → ∀ i, Silent ((bridge a).down v i)) ∧
    (∀ s, (∀ i, Silent (s i)) → Pure a ((bridge a).up s)) := by
  induction a with
  | atom => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b l r =>
    constructor
    · intro f h i
      have p := l.2 (fun _ => .var i) (fun _ => trivial)
      rw [Pure] at h
      exact r.1 _ (h _ p) (i+1)
    · intro s p
      rw [Pure]
      intro x h
      exact r.2 (fun i => .app a (s i) ((bridge a).down x i))
        (fun i => ⟨p i,l.1 x h i⟩)

theorem pure_tree (t : Tm Γ a) (p : symbols t = []) (e : Assignment Tree Γ)
    (h : ∀ {b} (x : Var Γ b), Pure b (e x)) : Pure a (eval rigid e t) := by
  induction t with
  | var x => exact h x
  | con => cases p
  | app f t l r =>
    rw [symbols,List.append_eq_nil_iff] at p
    have v := l p.1 e h
    rw [Pure] at v
    exact v _ (r p.2 e h)
  | lam _ ih =>
    rw [Pure]
    intro x u
    apply ih p (extend x e)
    intro _ i
    cases i with
    | vz => exact u
    | vs y => exact h y

theorem no_symbol (t : Tm Γ a) (p : Silent (code t)) : symbols t = [] := by
  induction t with
  | var => rfl
  | con => exact False.elim p
  | app _ _ l r => rw [symbols,l p.1,r p.2]; rfl
  | lam _ ih => exact ih p

theorem normalized_pure (t : Tm Γ a) (p : symbols t = []) : symbols (normal t) = [] := by
  obtain ⟨e,l⟩ := correct t
  apply no_symbol
  rw [← (Tally.long_code _).1 l,← e.same_nf]
  have h := pure_tree t p reflectVars
    (fun x => (pure_bridge _).2 (fun _ => .var x.level) (fun _ => trivial))
  exact (pure_bridge _).1 _ h _

def Below (Γ : Ctx) (n : Nat) := ∀ {a} (_ : Var Γ a), a.order ≤ n

theorem subformula (t : Tm Γ a) (p : symbols t = []) (g : Below Γ n) :
    (Long t → a.order ≤ n → top t ≤ n) ∧
    (Head t → a.order ≤ n ∧ top t ≤ n) := by
  induction t with
  | var x => exact ⟨fun _ h => h,fun _ => ⟨g x,g x⟩⟩
  | con => cases p
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l o
    cases l with
    | lam h =>
      obtain ⟨oa,ob⟩ := Nat.max_le.mp o
      have z : Below (a :: Γ) n := by
        intro _ i
        cases i with
        | vz => omega
        | vs i => exact g i
      exact Nat.max_le.mpr ⟨o,(ih p z).1 h ob⟩
  | @app Γ a b f t l r =>
    rw [symbols,List.append_eq_nil_iff] at p
    have step : Head (.app f t) → b.order ≤ n ∧ top (.app f t) ≤ n := by
      intro e
      cases e with
      | app h j =>
        obtain ⟨o,u⟩ := (l p.1 g).2 h
        obtain ⟨oa,ob⟩ := Nat.max_le.mp o
        exact ⟨ob,Nat.max_le.mpr ⟨ob,Nat.max_le.mpr ⟨u,(r p.2 g).1 j (by omega)⟩⟩⟩
    refine ⟨?_,step⟩
    intro h _
    cases h with
    | base j => exact (step j).2

theorem lower (t : Tm Γ a) (e : count (code t) = 1) (w : 0 < Γ.length)
    (g : ∀ {b} (i : Var Γ b), i.level = 0 → n ≤ b.order) : n ≤ top t := by
  induction t with
  | var i => exact g i (by simpa [code,count] using e)
  | con => cases e
  | lam _ ih =>
    refine Nat.le_trans (ih e (Nat.zero_lt_succ _) ?_) (Nat.le_max_right _ _)
    intro _ x h
    cases x with
    | vz => exact False.elim ((Nat.ne_of_gt w) h)
    | vs i => exact g i h
  | app f t l r =>
    rw [code,count] at e
    rw [top]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    by_cases z : count (code f) = 1
    · exact Nat.le_trans (l z w g) (Nat.le_max_left _ _)
    · exact Nat.le_trans (r (by omega) w g) (Nat.le_max_right _ _)

theorem exact_top (t : Tm [T] a) (p : symbols t = []) (e : count (nf t) = 1)
    (h : a.order ≤ T.order) : top (normal t) = T.order := by
  obtain ⟨c,l⟩ := correct t
  have g : Below [T] T.order := by
    intro _ i
    cases i with
    | vz => exact Nat.le_refl _
    | vs i => cases i
  rw [c.same_nf,(Tally.long_code _).1 l] at e
  refine Nat.le_antisymm ((subformula _ (normalized_pure _ p) g).1 l h)
    (lower _ e (Nat.zero_lt_succ _) ?_)
  intro _ i _
  cases i with
  | vz => exact Nat.le_refl _
  | vs i => cases i

def normalizeLeft (P : Problem) : Problem := ⟨P.unknowns,P.result,normal P.lhs,P.rhs⟩

theorem same_answer (P : Problem) : Solvable (normalizeLeft P) ↔ Solvable P := by
  have e := (correct P.lhs).1
  exact ⟨fun ⟨σ,w⟩ => ⟨σ,(e.subst σ).trans w⟩,
    fun ⟨σ,w⟩ => ⟨σ,(e.symm.subst σ).trans w⟩⟩

end Matching.OnceSix.Boundary
