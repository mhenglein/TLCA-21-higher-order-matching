import Boundary

/-! For every positive target depth a problem on two atoms forces a
    final extra change in every canonical solution. -/
namespace Matching.AtomPath.Alternating

open Examples Interpolation

def shade (n : Nat) := n % 2
abbrev T (n : Nat) := Ty.atom (shade n)
abbrev K := B ⇒ A
abbrev X (n : Nat) := K ⇒ T n

theorem flip (n : Nat) : gap (shade (n+1)) (shade n) = 1 := by
  unfold gap shade
  split <;> omega

def sample (i : Nat) : Obj K := fun _ _ => .con i
def env (i : Nat) : Assignment Tree [K] := extend (sample i) reflectVars
def viewAt {a : Ty} (t : Tm [K] a) (i : Nat) : Code :=
  (bridge a).down (eval rigid (env i) t) 0

def Plain {a : Ty} (f : Tm [K] a) :=
  ∀ i, ∃ s, eval rigid (env i) f = (bridge a).up s

inductive Kind : {a : Ty} → Tm [K] a → Prop
  | test : Kind (.var .vz : Tm [K] K)
  | rigid {a : Ty} {f : Tm [K] a} (p : Plain f) : Kind f

theorem classify {a : Ty} {Γ : Ctx} (f : Tm Γ a) (h : Head f) (e : Γ = [K]) : Kind (e ▸ f) := by
  induction f with
  | var x =>
    subst e
    cases x with
    | vz => exact .test
    | vs j => cases j
  | con i =>
    subst e
    exact .rigid (fun _ => ⟨fun _ => .con i,rfl⟩)
  | lam => cases h
  | @app Γ a b f u ih _ =>
    subst Γ
    cases h with
    | app hf _ =>
      apply Kind.rigid
      intro i
      cases ih hf rfl with
      | test => exact ⟨fun _ => .con i,rfl⟩
      | rigid q =>
        obtain ⟨s,h⟩ := q i
        refine ⟨fun d => .app a (s d) ((bridge a).down (eval rigid (env i) u) d),?_⟩
        rw [eval,h]
        rfl

theorem last {a : Ty} {j : Nat} {f : Tm [K] (a ⇒ .atom j)} (h : Plain f)
    (t : Tm [K] a) (i : Nat) :
    ∃ s, viewAt (.app f t) i = .app a s (viewAt t i) := by
  obtain ⟨s,e⟩ := h i
  refine ⟨s 0,?_⟩
  unfold viewAt
  rw [eval,e]
  rfl

theorem split_head {a : Ty} {j : Nat} (f : Tm [K] (a ⇒ .atom j)) (h : Head f) (u : Tm [K] a) :
    Plain f ∨ (a = B ∧ viewAt (.app f u) 1 = .con 1) := by
  cases classify f h rfl with
  | test => exact Or.inr ⟨rfl,rfl⟩
  | rigid q => exact Or.inl q

def tower (i : Nat) : Nat → Code
  | 0 => .con i
  | n+1 => .app (T n) (.con 7) (tower i n)

theorem at_leaf (t : Tm [K] A) (l : Long t)
    (p : viewAt t 1 = .con 1) (q : viewAt t 2 = .con 2) :
    1 ≤ changes 0 (code t) := by
  cases l with
  | base h =>
    cases h with
    | var x => cases x with | vs j => cases j
    | con i =>
      change Code.con i = .con 1 at p
      change Code.con i = .con 2 at q
      cases p; cases q
    | @app _ a _ f u hf _ =>
      cases classify f hf rfl with
      | test => exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_max_right _ _)
      | rigid z =>
        obtain ⟨_,r⟩ := last z u 1
        cases r.symm.trans p

theorem below (n : Nat) (t : Tm [K] (T n)) (l : Long t)
    (p : viewAt t 1 = tower 1 n) (q : viewAt t 2 = tower 2 n) :
    n + 1 ≤ changes (shade n) (code t) := by
  induction n with
  | zero => exact at_leaf t l p q
  | succ n ih =>
    rw [tower] at p q
    cases l with
    | base h =>
      cases h with
      | var x => cases x with | vs j => cases j
      | con i => cases p
      | @app _ a _ f u hf hu =>
        rcases split_head f hf u with z | ⟨_,test⟩
        ·
          obtain ⟨s,r⟩ := last z u 1
          obtain ⟨w,e⟩ := last z u 2
          obtain ⟨rfl,_,j⟩ := Code.app.inj (r.symm.trans p)
          have k := (Code.app.inj (e.symm.trans q)).2.2
          have v := ih u hu j k
          simp only [code,changes,T,Ty.result,flip]
          omega
        · cases test.symm.trans p

end Matching.AtomPath.Alternating
