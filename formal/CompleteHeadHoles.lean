import CompleteHeadRole

/-! An erased rigid subtree is a hole. Calls can share a completion
even when each call specifies a different part of that completion. -/
namespace Matching.CompleteHead

def covers : Code → Code → Bool
  | .con _, _ => true
  | .var n, .var m => decide (n = m)
  | .lam t, .lam u => covers t u
  | .app a f t, .app b g u => decide (a = b) && covers f g && covers t u
  | _, _ => false

variable {Γ : Ctx} {a b : Ty} {K : Sig} {q : Bool}

theorem covers_var {x : Var Γ a} {v : Tm Γ a}
    (h : covers (code (.var x)) (code v) = true) : v = .var x := by
  cases v <;> simp [code,covers] at h
  exact congrArg Tm.var (Var.inj h.symm)

theorem covers_lam {t : Tm (a :: Γ) b} {v : Tm Γ (a ⇒ b)}
    (h : covers (code (.lam t)) (code v) = true) :
    ∃ u, v = .lam u ∧ covers (code t) (code u) = true := by
  cases v <;> simp [code,covers] at h
  exact ⟨_,rfl,h⟩

theorem covers_app {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} {v : Tm Γ b}
    (h : covers (code (.app f t)) (code v) = true) :
    ∃ (g : Tm Γ (a ⇒ b)) (u : Tm Γ a), v = .app g u ∧ covers (code f) (code g) = true ∧ covers (code t) (code u) = true := by
  cases v <;> simp [code,covers] at h
  obtain ⟨⟨rfl,h⟩,k⟩ := h
  exact ⟨_,_,rfl,h,k⟩

def fuse : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a → Tm Γ a
  | _, _, .con _, u => u
  | _, _, .lam t, .lam u => .lam (fuse t u)
  | _, _, @Tm.app _ a _ f t, @Tm.app _ c _ g u =>
    if h : c = a then .app (fuse f (h ▸ g)) (fuse t (h ▸ u)) else .app f t
  | _, _, t, _ => t

theorem clean_fuse {t u : Tm Γ a} (l : Clean K q t) (r : Clean K q u) :
    Clean K q (fuse t u) := by
  induction t generalizing q with
  | var => exact l
  | con => exact r
  | lam _ ih =>
    cases u with
    | lam => exact ih (q := true) l r
    | _ => exact l
  | app f t ih iu =>
    cases u with
    | app g u =>
      rw [fuse]
      split
      · next h =>
        cases h
        have x := ih ⟨l.1.2.1,l.2.1⟩ ⟨r.1.2.1,r.2.1⟩
        have y := iu ⟨l.1.2.2,l.2.2⟩ ⟨r.1.2.2,r.2.2⟩
        exact ⟨⟨l.1.1,x.1,y.1⟩,x.2,y.2⟩
      · exact l
    | _ => exact l

theorem covers_self (x : Code) : covers x x = true := by
  induction x <;> simp_all [covers]

theorem common {t u w : Tm Γ a} (p : covers (code t) (code w) = true)
    (q : covers (code u) (code w) = true) :
    covers (code t) (code (fuse t u)) = true ∧ covers (code u) (code (fuse t u)) = true ∧
    covers (code (fuse t u)) (code w) = true := by
  induction t with
  | var =>
    obtain rfl := covers_var p
    exact ⟨p,q,p⟩
  | con =>
    exact ⟨rfl,covers_self _,q⟩
  | lam _ ih =>
    obtain ⟨v,rfl,h⟩ := covers_lam p
    cases u with
    | lam =>
      exact ih h q
    | con => exact ⟨covers_self _,rfl,p⟩
    | _ => cases q
  | app f s ih iu =>
    obtain ⟨g,z,rfl,l,d⟩ := covers_app p
    cases u with
    | app f' s' =>
      simp only [code,covers,Bool.and_eq_true,decide_eq_true_eq] at q
      obtain ⟨⟨rfl,v⟩,y⟩ := q
      obtain ⟨a,b,c⟩ := ih l v
      obtain ⟨a',b',c'⟩ := iu d y
      simp [fuse,code,covers,a,b,c,a',b',c']
    | con => exact ⟨covers_self _,rfl,p⟩
    | _ => cases q

def merge : Slot a → Slot a → Slot a
  | none, y => y
  | some x, none => some x
  | some x, some y => some (fuse x y)

theorem suitable_merge {x y : Slot a} (p : Suitable K x) (q : Suitable K y) :
    Suitable K (merge x y) := by
  cases x with
  | none => exact q
  | some x =>
    cases y with
    | none => exact p
    | some y =>
      intro _ eq
      cases eq
      exact clean_fuse (p _ rfl) (q _ rfl)

end Matching.CompleteHead
