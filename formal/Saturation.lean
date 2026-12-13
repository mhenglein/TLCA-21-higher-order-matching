import Tables

/-! Finite saturation over a fixed list of possible open judgements.
Depth is not bounded in the specification. Two terms at the same judgement
and in the same syntactic class can be exchanged if their semantic functions
agree on *all* assignments. -/
namespace Matching

theorem stabilizes {X : Type} (univ : List X) (R : Nat → X → Prop)
    (inc : ∀ {n x}, R n x → R (n+1) x)
    (inside : ∀ {n x}, R n x → x ∈ univ) :
    ∃ n ≤ univ.length, ∀ x, R (n+1) x → R n x := by
  by_cases h : ∃ n ≤ univ.length, ∀ x, R (n+1) x → R n x
  · exact h
  exfalso
  have growth : ∀ n ≤ univ.length + 1, ∃ l : List X,
      l.Nodup ∧ l.length = n ∧ ∀ x ∈ l, R n x := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[],by simp⟩
    | succ n ih =>
      intro le
      have k : n ≤ univ.length := Nat.le_of_succ_le_succ le
      obtain ⟨l,d,q,p⟩ := ih (Nat.le_succ_of_le k)
      have newRow : ∃ x, R (n+1) x ∧ ¬ R n x := by
        apply Classical.byContradiction
        intro none
        apply h
        refine ⟨n,k,fun x e => ?_⟩
        exact Classical.byContradiction fun ne => none ⟨x,e,ne⟩
      obtain ⟨x,hx,ne⟩ := newRow
      refine ⟨x :: l,List.nodup_cons.mpr ⟨fun m => ne (p _ m),d⟩,by simp [q],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact hx
      · exact inc (p _ m)
  obtain ⟨l,d,q,p⟩ := growth _ (Nat.le_refl _)
  have le := d.length_le_of_subset (l₂ := univ) (fun x m => inside (p x m))
  omega

abbrev Menu := List (Ctx × Ty)

def Admitted (M : Menu) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | Γ, a, .var _ => (Γ,a) ∈ M
  | Γ, a, .con _ => (Γ,a) ∈ M
  | Γ, a, .app f t => (Γ,a) ∈ M ∧ Admitted M f ∧ Admitted M t
  | Γ, a ⇒ b, .lam t => (Γ,a ⇒ b) ∈ M ∧ Admitted M t

namespace Saturation

variable {Γ : Ctx} {a b : Ty} {M : Menu} {F : Frame} {K : Sig} {n : Nat}

def Form (t : Tm Γ a) : Bool → Prop
  | true => Long t
  | false => Head t

def behavior (F : Frame) (t : Tm Γ a) : Assignment F.Base Γ → F.Value a :=
  fun e => eval F.interp e t

abbrev Row (F : Frame) :=
  Σ p : Ctx × Ty, Bool × (Assignment F.Base p.1 → F.Value p.2)

def allRows (F : Frame) (M : Menu) : List (Row F) :=
  M.flatMap fun p => [true,false].flatMap fun k =>
    (F.functions p.1 p.2).rows.map fun f => ⟨p,k,f⟩

def State (K : Sig) (M : Menu) (n : Nat) (r : Row F) :=
  ∃ u : Tm r.1.1 r.1.2, Form u r.2.1 ∧ Uses K u ∧ Admitted M u ∧
    depth u ≤ n ∧ behavior F u = r.2.2

def row (F : Frame) (t : Tm Γ a) (k : Bool) : Row F := ⟨(Γ,a),k,behavior F t⟩

theorem inside {r : Row F} (h : State K M n r) : r ∈ allRows F M := by
  rcases r with ⟨⟨Γ,a⟩,k,f⟩
  obtain ⟨u,_,_,m,_,_⟩ := h
  have hp : (Γ,a) ∈ M := by
    change Tm Γ a at u
    cases u with
    | var | con => exact m
    | app | lam => exact m.1
  exact List.mem_flatMap.mpr ⟨(Γ,a),hp,List.mem_flatMap.mpr
    ⟨k, by cases k <;> simp, List.mem_map.mpr ⟨f,Table.covers _ _,rfl⟩⟩⟩

theorem monotone {r : Row F} {m : Nat} (h : State K M n r)
    (le : n ≤ m) : State K M m r := by
  obtain ⟨u,l,g,k,d,q⟩ := h
  exact ⟨u,l,g,k,Nat.le_trans d le,q⟩

theorem app_cong {f f' : Tm Γ (a ⇒ b)} {t t' : Tm Γ a}
    (ef : behavior F f = behavior F f') (et : behavior F t = behavior F t') :
    behavior F (.app f t) = behavior F (.app f' t') := by
  funext e
  change (behavior F f e) (behavior F t e) = (behavior F f' e) (behavior F t' e)
  rw [ef,et]

theorem lam_cong {t t' : Tm (a :: Γ) b} (h : behavior F t = behavior F t') :
    behavior F (.lam t) = behavior F (.lam t') := by
  funext e v
  exact congrFun h (extend v e)

/-- If one step adds nothing, structural induction refolds every tree.
    The step uses the same assignment for all occurrences of a variable. -/
theorem stable (step : ∀ r : Row F, State K M (n+1) r → State K M n r)
    (t : Tm Γ a) (g : Uses K t) (m : Admitted M t) (k : Bool) (l : Form t k) :
    State K M n (row F t k) := by
  induction t generalizing k with
  | var | con => exact step _ ⟨_,l,g,m,Nat.succ_le_succ (Nat.zero_le _),rfl⟩
  | lam t ih =>
    cases k with
    | false => cases (show Head (.lam t) from l)
    | true =>
      cases (show Long (.lam t) from l) with
      | lam h =>
        obtain ⟨u,p,q,j,d,e⟩ := ih g m.2 true h
        exact step _ ⟨.lam u,Long.lam p,q,⟨m.1,j⟩,Nat.succ_le_succ d,lam_cong e⟩
  | @app Γ a b f s ihf ihs =>
    have head : Head (.app f s) := by
      cases k with
      | false => exact l
      | true =>
        cases (show Long (.app f s) from l) with
        | base j => exact j
    cases head with
    | app p q =>
      obtain ⟨u,lu,gu,mu,du,eu⟩ := ihf g.1 m.2.1 false p
      obtain ⟨v,lv,gv,mv,dv,ev⟩ := ihs g.2 m.2.2 true q
      have fuv : Form (.app u v) k := by
        cases k with
        | false => exact Head.app lu lv
        | true =>
          cases (show Long (.app f s) from l)
          exact Long.base (.app lu lv)
      exact step _ ⟨.app u v,fuv,⟨gu,gv⟩,⟨m.1,mu,mv⟩,
        Nat.max_le.mpr ⟨Nat.le_succ_of_le du,Nat.succ_le_succ dv⟩,app_cong eu ev⟩

def cap (F : Frame) (M : Menu) := (allRows F M).length

theorem pump (F : Frame) (t : Tm Γ a) (l : Long t) (g : Uses K t) (m : Admitted M t) :
    ∃ u : Tm Γ a, Bounded K (cap F M) u ∧ Admitted M u ∧ behavior F u = behavior F t := by
  obtain ⟨n,le,h⟩ := stabilizes (allRows F M) (State K M)
    (fun e => monotone e (Nat.le_succ _)) (fun p => inside p)
  obtain ⟨u,lu,gu,mu,du,eu⟩ := monotone (stable h t g m true l) le
  exact ⟨u,⟨lu,gu,du⟩,mu,eu⟩

end Saturation
end Matching
