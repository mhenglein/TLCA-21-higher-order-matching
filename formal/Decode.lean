import Remove

/-! Recover one closed proposal from an occurrence under binders.
    A successful conversion check, rather than an assumption on how
    the subtree was formed, will justify using the proposal. -/
namespace Matching.Focus
variable {Γ : Ctx} {a b : Ty} {i d : Nat}

def fromLevel (a : Ty) (k : Nat) : (Γ : Ctx) → Option (Var Γ a)
  | [] => none
  | b :: Γ => if k = Γ.length then
      if p : b = a then some (p ▸ (Var.vz : Var (b :: Γ) b)) else none
    else (fromLevel a k Γ).map Var.vs

theorem level_read (j : Var Γ a) : fromLevel a j.level Γ = some j := by
  induction j with
  | vz => simp [fromLevel,Var.level]
  | vs j ih =>
    rw [Var.level,fromLevel,ite_eq_right (Nat.ne_of_lt j.lt),ih]
    rfl

def decode : Code → (Γ : Ctx) → (a : Ty) → Option (Tm Γ a)
  | .var k, Γ, a => (fromLevel a k Γ).map Tm.var
  | .con r, _, _ => some (.con r)
  | .app a f x, Γ, b => do
    let g ← decode f Γ (a ⇒ b)
    let v ← decode x Γ a
    return .app g v
  | .lam _, _, .atom _ => none
  | .lam t, Γ, .arr a b => (decode t (a :: Γ) b).map Tm.lam

theorem decoded (v : Tm Γ a) : decode (code v) Γ a = some v := by
  induction v with
  | var j => rw [code,decode,level_read]; rfl
  | con => rfl
  | app _ _ ih ik => rw [code,decode,ih,ik]; rfl
  | lam _ ih => rw [code,decode,ih]; rfl

def padding (d : Nat) := List.replicate d (Ty.atom 0)

def defaults : Sub Γ [] := fun {a} _ => spare [] a

def propose (i d : Nat) (c : Code) : Tm [] (.atom i) :=
  match decode c (padding d) (.atom i) with
  | some t => sub defaults t
  | none => .con 0

theorem elevated (x : Tm [] (.atom i)) :
    nf (sub (empty : Sub [] Γ) x) = atDepth x Γ.length := by
  unfold nf atDepth
  rw [eval_sub]
  have h : (fun {a} (y : Var [] a) => eval rigid (reflectVars (Γ := Γ)) (empty y)) =
      @reflectVars [] := by
    funext _ j
    cases j
  rw [h]
  rfl

theorem proposal (x : Tm [] (.atom i)) (d : Nat) :
    Conv (propose i d (atDepth x d)) x := by
  obtain ⟨u,h,_,e⟩ := normal_exists (sub (empty : Sub [] (padding d)) x)
  rw [elevated,show (padding d).length = d by simp [padding]] at e
  rw [propose,← e,decoded]
  have z := h.symm.subst defaults
  rw [sub_closed] at z
  exact z

end Matching.Focus
