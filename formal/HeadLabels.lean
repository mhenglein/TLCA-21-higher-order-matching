import Histogram

/-! Direct occurrence counts. This second definition simply counts each
    constant and each variable occurrence marked by its binder. -/
namespace Matching.Tally
open Visibility Interpolation

variable {Γ : Ctx} {a : Ty} {w : Price} {P : Problem}

def occurrences (w : Price) : {Γ : Ctx} → {a : Ty} → Roles Γ → Bool → Tm Γ a → Nat
  | _,a,r,_,.var x => if r x then w (a,none) else 0
  | _,a,_,_,.con i => w (a,some i)
  | _,_,r,q,.lam t => occurrences w (more r q) q t
  | _,_,r,_,.app f t => occurrences w r false f + occurrences w r (fixed r f) t

theorem counts (w : Price) (t : Tm Γ a) (r : Roles Γ) (q : Bool) :
    count w r q t = occurrences w r q t := by
  induction t generalizing q with
  | var | con => simp [count,below,charge,code,label,fixed,occurrences]
  | lam t ih =>
    rw [occurrences,← ih]
    simp [count,below,charge,fixed]
  | app f t l h =>
    rw [occurrences,← l,← h]
    simp only [count,below,charge,code,label,fixed]
    omega

theorem function_label {σ : Candidate P} (l : Normal σ) (h : AtomPath.Least P (pack P.result σ))
    (a b : Ty) (name : Option Nat) :
    mass (copies (a ⇒ b,name)) σ ≤ total (copies (a ⇒ b,name)) P.result (nf P.rhs) := by
  apply nonleaf l h
  intro i u
  simp [copies]

theorem long_code (t : Tm Γ a) :
    (Long t → nf t = code t) ∧
    (Head t → ∃ s, eval rigid reflectVars t = (bridge a).up s ∧ s Γ.length = code t) := by
  induction t with
  | var x =>
    refine ⟨?_,fun _ => ⟨fun _ => .var x.level,rfl,rfl⟩⟩
    intro h; cases h; rfl
  | con i =>
    refine ⟨?_,fun _ => ⟨fun _ => .con i,rfl,rfl⟩⟩
    intro h; cases h; rfl
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro h
    cases h with
    | lam ht =>
      have env : @extend Γ a Tree ((bridge a).up (fun _ => .var Γ.length)) reflectVars =
          @reflectVars (a :: Γ) := by
        funext _ x
        cases x <;> rfl
      change Code.lam ((bridge b).down (eval rigid (extend _ reflectVars) t)
        (Γ.length+1)) = _
      rw [env]
      exact congrArg Code.lam (ih.1 ht)
  | @app Γ a b f t l h =>
    have z (q : Head (.app f t)) : ∃ s, eval rigid reflectVars (.app f t) = (bridge b).up s ∧
        s Γ.length = code (.app f t) := by
      cases q with
      | app hf ht =>
        obtain ⟨s,e,d⟩ := l.2 hf
        refine ⟨fun n => .app a (s n) ((bridge a).down (eval rigid reflectVars t) n),?_,?_⟩
        · rw [eval,e]; rfl
        · exact congr (congrArg (Code.app a) d) (h.1 ht)
    refine ⟨?_,z⟩
    intro u
    cases u with
    | base hd =>
      obtain ⟨s,e,d⟩ := z hd
      rw [nf,e]
      exact d

theorem all_fixed (w : Price) (t : Tm Γ a) (r : Roles Γ) (q : Bool)
    (h : ∀ {b} (i : Var Γ b), r i = true) :
    (Long t → (a = Ty.atom a.result ∨ q = true) →
      count w r q t = total w a (code t)) ∧
    (Head t → fixed r t = true ∧ below w r false t = inside w (code t)) := by
  induction t generalizing q with
  | var i =>
    refine ⟨?_,fun _ => ⟨h i,rfl⟩⟩
    intro l _; cases l
    simp [count,below,charge,fixed,h,total,inside,code,Ty.result]
  | con =>
    refine ⟨?_,fun _ => ⟨rfl,rfl⟩⟩
    intro l _; cases l; rfl
  | @lam A Γ _ t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l b
    have e := b.resolve_left (by intro z; cases z)
    subst q
    cases l with
    | lam ht =>
      have y : ∀ {a} (x : Var (A :: Γ) a), more r true x = true := by
        intro _ x
        cases x with
        | vz => rfl
        | vs x => exact h x
      have u := (ih (more r true) true y).1 ht (.inr rfl)
      simp only [count,below,charge,fixed,Bool.false_eq_true,ite_false,Nat.add_zero]
      exact u
  | app f t l u =>
    have z : Head (.app f t) → fixed r (.app f t) = true ∧
        below w r false (.app f t) = inside w (code (.app f t)) := by
      intro e
      cases e with
      | app hf ht =>
        obtain ⟨x,y⟩ := (l r false h).2 hf
        exact ⟨x,congr (congrArg Nat.add y) ((u r _ h).1 ht (.inr x))⟩
    refine ⟨?_,z⟩
    intro g _
    cases g with
    | base hd =>
      obtain ⟨x,y⟩ := z hd
      rw [count,charge,ite_eq_left x]
      exact congrArg (fun n => n + _) y

end Matching.Tally
