import RelayFull

/-! First pass. Change any group of heads to blanks together.
One surviving head suffices to pay for keeping the whole group.
This pass only has to protect successful prints. -/
namespace Matching.Relay

open Profile (Mask Keeps full)

variable {Γ : Ctx} {a : Ty}

def Intact (s : Mask → Out) :=
  ∀ c, s full = some c → ∃ L : List Nat, L.length ≤ c.size ∧
    ∀ m, Keeps m L → s m = some c

def Protect : (a : Ty) → (Mask → V a) → Prop
  | .atom _, x => Intact x
  | .arr a b, f => ∀ v, Protect a v → Protect b (fun m => f m (v m))

theorem unchanged (s : Out) : Intact (fun _ => s) := fun _ e => ⟨[],Nat.zero_le _,fun _ _ => e⟩

theorem Intact.combine {s t : Mask → Out} (h : Intact s) (q : Intact t) :
    Intact (fun m => Relay.combine (s m) (t m)) := by
  intro c e
  obtain ⟨u,v,a,b,rfl⟩ := peel e
  obtain ⟨L,x,y⟩ := h u a
  obtain ⟨M,i,j⟩ := q v b
  refine ⟨L ++ M,by rw [List.length_append,Print.size_join]; exact Nat.add_le_add x i,?_⟩
  intro m p
  dsimp only
  rw [y m (fun _ k => p _ (List.mem_append_left _ k)),j m (fun _ k => p _ (List.mem_append_right _ k))]
  rfl

theorem protect_view (a : Ty) :
    (∀ v, Protect a v → Intact (fun m => (view a).down (v m))) ∧
    (∀ s, Intact s → Protect a (fun m => (view a).up (s m))) := by
  induction a with
  | atom => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b ha hb =>
    constructor
    · intro f h
      exact hb.1 _ (h _ (ha.2 _ (unchanged _)))
    · intro s h v q
      exact hb.2 _ (h.combine (ha.1 v q))

theorem protect_act (t : Tm Γ a) (C : Mask → Constants Paper)
    (e : Mask → Tape V Γ) (d : Nat)
    (r : ∀ b j, Protect b (fun m => C m b j))
    (h : ∀ {b} (i : Var Γ b) k, Protect b (fun m => e m i k)) :
    Protect a (fun m => act (C m) (e m) d t) := by
  induction t generalizing d with
  | var j => exact h j d
  | con j => exact r _ j
  | app f t ih it =>
    have w := ih e d h
    rw [Protect] at w
    exact w _ (it e (d+1) h)
  | lam t ih =>
    intro v p
    apply ih (fun m => pushIn (e m) (v m))
    intro _ j k
    cases j with
    | vz => exact p
    | vs i => exact h i k

theorem off_up (a : Ty) : (view a).up none = zero hole.1 a := by
  induction a with
  | atom => rfl
  | arr a b _ ih =>
    funext v
    change (view b).up (combine none _) = _
    cases (view a).down v <;> exact ih

def ink (d : Nat) (m : Mask) : Out := if m d then some (dot []) else none

theorem intact_ink (d : Nat) : Intact (ink d) := by
  intro c p
  exact ⟨[d],c.pos,fun m h => by rw [ink,ite_eq_left (h d List.mem_cons_self)]; exact p⟩

theorem protect_term (d : Nat) (t : Tm Γ a) :
    Protect a (fun m => if m d then (inkTerm t id).1 else (strip t).1) := by
  let C : Mask → Constants Paper := fun m b _ => (view b).up (ink d m)
  let e : Mask → Tape V Γ := fun m {b} _ _ => (view b).up (ink d m)
  have eq : (fun m => if m d then (inkTerm t id).1 else (strip t).1) =
      (fun m => act (C m) (e m) 0 t) := by
    funext m
    dsimp only [C,e,ink]
    cases m d
    · simp only [Bool.false_eq_true,ite_false,off_up]
      exact (act_eval (erased hole.1) t (outside _) 0).symm
    · rfl
  rw [eq]
  exact protect_act t C e 0 (fun b _ => (protect_view b).2 _ (intact_ink d))
    (fun _ _ => (protect_view _).2 _ (intact_ink d))

end Matching.Relay
