import Layer

namespace Matching.Visibility

variable {Γ : Ctx} {a : Ty} {P : Problem} {r : Nat → Nat}
    {k d : Nat} {roles : Roles Γ}

def weight (r : Nat → Nat) (a : Ty) := a.arity + r a.result
def largest (P : Problem) (r : Nat → Nat) := peak (P.palette.map (weight r))

theorem weight_le (r : Nat → Nat) (h : a ∈ P.palette) : weight r a ≤ largest P r :=
  le_peak (List.mem_map.mpr ⟨a,h,rfl⟩)

def RoleOK (P : Problem) (r : Nat → Nat) (roles : Roles Γ) :=
  Γ ⊆ P.palette ∧ ∀ {a} (x : Var Γ a), roles x = false → HeadOK r a

theorem ok_more {q : Bool} (c : RoleOK P r roles)
    (h : q = false → HeadOK r a) (m : a ∈ P.palette) :
    RoleOK P r (more (a := a) roles q) := by
  constructor
  · intro t i
    rcases List.mem_cons.mp i with rfl | u
    · exact m
    · exact c.1 u
  · intro t x
    cases x with
    | vz => exact h
    | vs i => exact c.2 i

theorem at_base {i : Nat} {t : Tm Γ (.atom i)} (h : Head t)
    (roles : Roles Γ) (q : Bool) (k d : Nat) :
    (prune (some k) roles q d t).1 =
    if fixed roles t = true ∧ some k = some d then .con 0
    else (prune (some k) roles false d t).2 := by
  cases h <;> rfl

def HeadBound (P : Problem) (r : Nat → Nat) (k d : Nat) (roles : Roles Γ)
    (t : Tm Γ a) :=
  let v := (prune (some k) roles false d t).2
  a ∈ P.palette ∧ (fixed roles t = false → HeadOK r a) ∧
    Head v ∧ Uses P.alphabet v ∧ height v ≤ (k-d) * largest P r + r a.result

def LongBound (P : Problem) (r : Nat → Nat) (k d : Nat) (roles : Roles Γ)
    (q : Bool) (t : Tm Γ a) :=
  let v := (prune (some k) roles q d t).1
  Long v ∧ Uses P.alphabet v ∧ height v ≤ (k-d) * largest P r + weight r a

theorem ground_bound {i : Nat} {t : Tm Γ (.atom i)} (h : Head t)
    (le : d ≤ k) (q : Bool)
    (step : next d (fixed roles t) ≤ k → HeadBound P r k d roles t) :
    LongBound P r k d roles q t := by
  unfold LongBound
  rw [at_base h]
  split
  · exact ⟨.base (.con _),Or.inr ⟨_,rfl,rfl⟩,Nat.zero_le _⟩
  · next ne =>
    have can : next d (fixed roles t) ≤ k := by
      unfold next
      split
      · next yes =>
        have different : k ≠ d := fun e => ne ⟨yes,congrArg some e⟩
        omega
      · exact le
    obtain ⟨_,_,l,g,p⟩ := step can
    exact ⟨.base l,g,by simpa only [weight,Ty.arity,Nat.zero_add] using p⟩

theorem child_bound {a b : Ty} {q : Bool}
    (le : next d q ≤ k) (m : a ∈ P.palette)
    (h : q = false → HeadOK r (a ⇒ b)) :
    (k - next d q) * largest P r + weight r a ≤
      (k - d) * largest P r + r b.result := by
  cases q with
  | false => exact Nat.add_le_add_left (h rfl).1 _
  | true =>
    change d + 1 ≤ k at le
    have eq : k - d = (k - next d true) + 1 := by
      change k - d = k - (d+1) + 1
      omega
    rw [eq,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_left (weight_le r m) _) (Nat.le_add_right _ _)

theorem prune_weight (P : Problem) (r : Nat → Nat) (k : Nat) (t : Tm Γ a)
    (roles : Roles Γ) (ctx : RoleOK P r roles) (g : Uses P.alphabet t)
    (d : Nat) :
    (Long t → a ∈ P.palette → ∀ q : Bool, (q = false → LongOK r a) →
      d ≤ k → LongBound P r k d roles q t) ∧
    (Head t → Ty.atom a.result ∈ P.palette →
      next d (fixed roles t) ≤ k → HeadBound P r k d roles t) := by
  induction t generalizing d with
  | @var Γ a x =>
    have step : next d (fixed roles (.var x)) ≤ k →
        HeadBound P r k d roles (.var x) := fun _ =>
      ⟨ctx.1 x.mem,ctx.2 x,.var _,trivial,Nat.zero_le _⟩
    refine ⟨?_,fun _ _ => step⟩
    intro l _ q _ le
    cases l with
    | base h => exact ground_bound h le q step
  | @con Γ a i =>
    have step : Ty.atom a.result ∈ P.palette → next d (fixed roles (.con i : Tm Γ a)) ≤ k →
        HeadBound P r k d roles (.con i : Tm Γ a) := fun m _ =>
      ⟨palette_symbol g m,(by simp [fixed]),.con _,g,Nat.zero_le _⟩
    refine ⟨?_,fun _ => step⟩
    intro l m q _ le
    cases l with
    | base h => exact ground_bound h le q (step (result_mem m))
  | @lam a Γ b t ih =>
    constructor
    · intro l m q ok le
      cases l with
      | lam h =>
        obtain ⟨ma,mb⟩ := palette_closed m
        have c := ok_more (q := q) ctx (fun e => (ok e).1) ma
        obtain ⟨l',g',p⟩ := (ih _ c g d).1 h mb q (fun e => (ok e).2) le
        refine ⟨Long.lam l',g',?_⟩
        change height (prune (some k) (more roles q) q d t).1 + 1 ≤
          (k - d) * largest P r + (b.arity + 1 + r b.result)
        refine Nat.le_trans (Nat.succ_le_succ p) ?_
        unfold weight
        omega
    · intro h; cases h
  | @app Γ a b f t ihf iht =>
    have step : Head (.app f t) → Ty.atom b.result ∈ P.palette →
        next d (fixed roles f) ≤ k → HeadBound P r k d roles (.app f t) := by
      intro h m le
      cases h with
      | app hf ht =>
        obtain ⟨mf,ok,lf,gf,df⟩ := (ihf roles ctx g.1 d).2 hf m le
        obtain ⟨ma,mb⟩ := palette_closed mf
        have hq : fixed roles f = false → LongOK r a := fun e => (ok e).2.1
        obtain ⟨lt,gt,dt⟩ := (iht roles ctx g.2 _).1 ht ma (fixed roles f) hq le
        exact ⟨mb,fun e => (ok e).2.2,.app lf lt,⟨gf,gt⟩,
          Nat.max_le.mpr ⟨df,Nat.le_trans dt (child_bound le ma ok)⟩⟩
    refine ⟨?_,step⟩
    intro l m q _ le
    cases l with
    | base h => exact ground_bound h le q (step h (result_mem m))

end Matching.Visibility
