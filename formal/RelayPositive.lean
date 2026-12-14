import RelayChange

/-! Combine the supports from the two passes. The first switch
can be turned back on at every depth kept in either pass. -/
namespace Matching.Relay

open Profile (Mask Labels Keeps full enable emit add change)

variable {Γ Δ : Ctx} {a b : Ty} {i : Nat}

theorem support (p : Labels Γ) (σ : Sub Γ Δ) (t : Tm Γ (.atom i))
    {c : Print} (e : (body p σ t full full).1 = some c) :
    ∃ L : List Nat, L.length < 2 * c.size ∧
      ∀ m, Keeps m L → body p σ t m m = body p σ t full full := by
  obtain ⟨L,l,u⟩ := first p σ t _ e
  have yes : Keeps (enable L) L := fun _ h => decide_eq_true h
  have r : body p σ t (enable L) full = body p σ t full full :=
    restore_body p σ t (fun _ _ => rfl) c (u _ yes)
  have h : GoodAt (fun n => body p σ t (enable L) n) := (second p σ t _).2 id
  obtain ⟨M,k,q⟩ := h.bound (u _ yes)
  refine ⟨L ++ M,by rw [List.length_append]; omega,?_⟩
  intro m j
  have sub : Extends (enable L) m := fun _ h => j _ (List.mem_append_left _ (of_decide_eq_true h))
  have z := (q m (fun _ b => j _ (List.mem_append_right _ b))).trans r
  exact (restore_body p σ t sub c ((congrArg Prod.fst z).trans e)).symm.trans z

def Matches (m : Mask) (p : Labels Γ) (e : Assignment Tree Γ) (w : Tape Obj Γ) :=
  ∀ {a} (x : Var Γ a) d, w x d = eval rigid e (emit m d (p x) x)

theorem under {m : Mask} {p : Labels Γ} {e : Assignment Tree Γ}
    {w : Tape Obj Γ} (h : Matches m p e w) (v : Obj a) :
    Matches m (add p .keep) (extend v e) (pushIn w v) := by
  intro _ x d
  cases x with
  | vz => rfl
  | vs j =>
    change w j d = eval rigid (extend v e) (emit m d (p j) (.vs j))
    refine (h j d).trans ?_
    dsimp only
    cases p j with
    | keep => rfl
    | drop i k =>
      cases b : m d <;> simp [emit,b,fallback_tree,eval,extend] <;> rfl

theorem changes {m : Mask} (t : Tm Γ a) (d : Nat) (p : Labels Γ)
    (e : Assignment Tree Γ) (w : Tape Obj Γ) (h : Matches m p e w) :
    act rigid w d t = eval rigid e (change m p d t) := by
  induction t generalizing d with
  | var j => exact h j d
  | con => rfl
  | app f x l r => rw [act,change,eval,l _ _ _ _ h,r _ _ _ _ h]
  | lam t ih =>
    rw [act,change,eval]
    funext v
    exact ih _ _ _ _ (under h v)

theorem code (p : Labels Γ) (σ : Sub Γ Δ) (t : Tm Γ a) (m : Mask) :
    (body p σ t m m).2 = eval rigid reflectVars (sub σ (change m p 0 t)) := by
  rw [eval_sub]
  apply changes t 0 p _ (fun x k => (board p σ m m x k id).2)
  intro _ j d
  dsimp only [board]
  cases p j with
  | keep => exact actual _ _
  | drop i k =>
    cases b : m d <;> simp [entry,b,swap,emit,fallback_tree,actual,eval]

end Matching.Relay
