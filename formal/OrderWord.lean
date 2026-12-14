import Normal

/-! Detecting a pure word of unary variables by two leaf tests. -/
namespace Matching.OrderWord

abbrev O := Ty.atom 0
abbrev D := O ⇒ O
abbrev Two (_ : Nat) := Bool
abbrev Letter (Γ : Ctx) := Var Γ D

def reset (b : Bool) : (a : Ty) → Val Two a
  | .atom _ => b
  | .arr _ d => fun _ => reset b d

def bits : Constants Two := fun a i => reset (i == 2) a
def nilEnv {A : Nat → Type} : Assignment A [] := fun i => nomatch i

variable {Γ Δ : Ctx} {a : Ty} {I : Type}

def run (f : I → Tm Δ D) : List I → Tm Δ O → Tm Δ O
  | [], z => z
  | i :: l, z => .app (f i) (run f l z)

def block (l : List (Letter Γ)) : Tm Γ D :=
  .lam (run (fun i => .var (.vs i)) l (.var .vz))

def Unary (Γ : Ctx) := ∀ {a}, Var Γ a → a = D

def given (h : Unary Γ) (x : Letter Γ → Tm Δ D) : Sub Γ Δ :=
  fun i => by cases h i; exact x i

def idTm : Tm [] D := .lam (.var .vz)
def leaf : Tm [] O := .con 1
def mark : Tm [] D := .con 2
def goal : Tm [] O := .app mark leaf

def Trace (Γ : Ctx) : (a : Ty) → Val Two a → Val Two a → Obj a → Prop
  | .atom _, x, y, z => x ≠ y → ∃ l : List (Letter Γ),
      z = eval rigid (reflectVars (Γ := O :: Γ))
        (run (fun i => .var (.vs i)) l (.var .vz))
  | .arr b c, f, g, k => ∀ x y z, Trace Γ b x y z → Trace Γ c (f x) (g y) (k z)

theorem reset_trace (a : Ty) (b : Bool) (z : Obj a) :
    Trace Γ a (reset b a) (reset b a) z := by
  induction a with
  | atom _ => exact fun ne => (ne rfl).elim
  | arr _ _ _ ih => exact fun _ _ _ _ => ih _

theorem trace (t : Tm Δ a) (e e' : Assignment Two Δ) (v : Assignment Tree Δ)
    (p : ∀ {b} (j : Var Δ b), Trace Γ b (e j) (e' j) (v j)) :
    Trace Γ a (eval bits e t) (eval bits e' t) (eval rigid v t) := by
  induction t with
  | var i => exact p i
  | con i => exact reset_trace _ _ _
  | app _ _ l r => exact l e e' v p _ _ _ (r e e' v p)
  | lam _ ih =>
    intro x y z q
    apply ih (extend x e) (extend y e') (extend z v)
    intro _ j
    cases j with
    | vz => exact q
    | vs k => exact p k

def allId (h : Unary Γ) : Assignment Two Γ :=
  fun j => eval bits nilEnv (given h (fun _ => idTm) j)

theorem word_of_change (h : Unary Γ) (t : Tm Γ D)
    {x y : Bool} (p : eval bits (allId h) t x ≠ eval bits (allId h) t y) :
    ∃ l : List (Letter Γ), Conv t (block l) := by
  have v : Trace Γ D (eval bits (allId h) t) (eval bits (allId h) t)
      (eval rigid (reflectVars (Γ := O :: Γ)) (ren shift t)) := by
    rw [eval_ren]
    apply trace
    intro b i
    cases h i
    intro r s z q ne
    obtain ⟨l,w⟩ := q ne
    exact ⟨i :: l,by rw [w]; rfl⟩
  have e : Trace Γ O x y (reflectVars (Γ := O :: Γ) .vz) :=
    fun _ => ⟨[],rfl⟩
  obtain ⟨l,w⟩ := v x y _ e p
  refine ⟨l,(Conv.eta t).trans (.lam (conv_iff.mpr ?_))⟩
  exact congrArg (fun u : Obj O => u (O :: Γ).length) w

end Matching.OrderWord
