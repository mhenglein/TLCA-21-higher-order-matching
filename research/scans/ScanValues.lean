import ScanCollapse

namespace Matching.Scan

abbrev Empty : Assignment N [] := fun x => nomatch x

theorem down {Γ : Ctx} {a : Ty} (t : Tm Γ a) (e : Assignment N Γ)
    (p : GroundConversion.Env (Γ.map forget))
    (h : ∀ {b} (x : Var Γ b), Same b (forget b) (e x) (p (index x))) :
    Same a (forget a) (eval constants e t) (GroundConversion.ev (collapse t) p) := by
  induction t with
  | var x => exact h x
  | con i => exact interpret _ _ _
  | app f x l r => exact l e p h _ _ (r e p h)
  | lam t ih =>
    intro x y v
    apply ih
    intro b z
    cases z with
    | vz => exact v
    | vs i => exact h i

theorem up {g : List GT} {a : GT} (t : GTm g a) (e : Assignment N (g.map mono))
    (p : GroundConversion.Env g)
    (h : ∀ {b} (x : GV g b), Same (mono b) b (e (name x)) (p x)) :
    Same (mono a) a (eval constants e (put t)) (GroundConversion.ev t p) := by
  induction t with
  | var x => exact h x
  | a => rfl
  | c => exact fun _ _ k => congrArg Nat.succ k
  | app f x l r => exact l e p h _ _ (r e p h)
  | lam t ih =>
    intro x y v
    apply ih
    intro b z
    cases z with
    | z => exact v
    | s i => exact h i

def recover {a : GT} (t : Tm [] (mono a)) : GTm [] a :=
  cast (congrArg (GroundConversion.Term []) (retract a)) (collapse t)

theorem transport {a : Ty} {b c : GT} (h : b = c) (t : GTm [] b) (x : Val N a)
    (u : Same a b x (GroundConversion.ev t GroundConversion.emptyEnv)) :
    Same a c x (GroundConversion.ev (cast (congrArg (GroundConversion.Term []) h) t)
      GroundConversion.emptyEnv) := by
  cases h
  exact u

theorem recovery {a : GT} (t : Tm [] (mono a)) :
    Same (mono a) a (eval constants Empty t)
      (GroundConversion.ev (recover t) GroundConversion.emptyEnv) :=
  transport (retract a) _ _ (down t Empty GroundConversion.emptyEnv (fun i => nomatch i))

end Matching.Scan
