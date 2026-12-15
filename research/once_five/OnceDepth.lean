import OnceCompile

/-! A block of at most L function variables is charged only at a
retained head. All other heads take reducible arguments. -/
namespace Matching.OnceFive
open Ground
variable {Γ Δ Ξ : Ctx} {a b : Ty} {P : Problem} {n j d : Nat} {K : List Nat}

def left (K : List Nat) (d : Nat) := (K.filter (fun i => decide (d ≤ i))).length
def block (P : Problem) := peak (P.palette.map Ty.arity)
def fee (P : Problem) (K : List Nat) (d : Nat) := left K d * block P

theorem pay (P : Problem) (K : List Nat) (d : Nat) :
    fee P K (d+1) + (if d ∈ K then block P else 0) ≤ fee P K d := by
  have h : left K (d+1) + (if d ∈ K then 1 else 0) ≤ left K d := by
    induction K with
    | nil => simp [left]
    | cons x xs ih =>
      simp only [left,List.filter_cons,List.mem_cons,decide_eq_true_eq] at *
      by_cases hx : d ∈ xs <;> by_cases he : d = x <;>
        simp only [hx,he,or_true,or_false,ite_true,ite_false] at * <;>
        (repeat' split) <;> (try simp only [List.length_cons]) <;> omega
  have l := Nat.mul_le_mul_right (block P) h
  rw [Nat.add_mul] at l
  unfold fee
  by_cases w : d ∈ K <;> simpa [w] using l

def Pair (P : Problem) (n j : Nat) (σ τ : Sub Γ Δ) :=
  ∀ {a} (i : Var Γ a), a ∈ P.palette ∧ a.order ≤ 4 ∧ Can P j (σ i) ∧
    ∀ {Ξ : Ctx} (ρ : Ren Δ Ξ), Room P n Ξ → Red P j a (ren ρ (τ i))

theorem add (z : Stable P n j) {σ τ : Sub Γ Δ} (h : Pair P n j σ τ)
    (ρ : Ren Δ Ξ) (m : a ∈ P.palette) (o : a.order ≤ 2)
    {s : Tm Ξ a} (v : Can P j s) :
    Pair P n j (push s (fun i => ren ρ (σ i))) (push s (fun i => ren ρ (τ i))) := by
  intro b i
  cases i with
  | vz =>
    refine ⟨m,by omega,v,?_⟩
    intro Θ μ u
    exact (low z _ u m).2 (by omega) (v.renamed μ)
  | vs i =>
    obtain ⟨p,q,r,l⟩ := h i
    refine ⟨p,q,r.renamed ρ,?_⟩
    intro Θ μ u
    change Red P j b (ren μ (ren ρ (τ i)))
    rw [ren_ren]
    exact l _ u

def Goal (P : Problem) (j : Nat) (q : Bool) (t : Tm Γ a) :=
  if q then Can P j t else Red P j a t

def Charge (q : Bool) (a : Ty) := if q then a.arity else 0

theorem compile (z : Stable P n j) (K : List Nat) (t : Tm Γ a)
    (u : Uses [] t) (σ τ : Sub Γ Δ) (h : Pair P n j σ τ) (g : Room P n Δ) (d : Nat) :
    (Long t → a ∈ P.palette → a.order ≤ 3 → ∀ q : Bool,
      (higher Δ).length + fee P K d + Charge q a ≤ n →
      Goal P j q (mix K d t σ τ)) ∧
    (Head t → Ty.atom a.result ∈ P.palette → (higher Δ).length + fee P K d ≤ n →
      a ∈ P.palette ∧ a.order ≤ 4 ∧ Goal P j (decide (d ∈ K)) (mix K d t σ τ)) := by
  have base {Δ : Ctx} {d : Nat} {i : Nat} {v : Tm Δ (.atom i)} (m : Ty.atom i ∈ P.palette)
      (r : Goal P j (decide (d ∈ K)) v) (q : Bool) : Goal P j q v := by
    have c : Can P j v := by
      unfold Goal at r
      split at r
      · exact r
      · exact r m
    cases q
    · exact fun _ => c
    · exact c
  induction t generalizing Δ d with
  | var i =>
    obtain ⟨m,o,c,r⟩ := h i
    have b : Goal P j (decide (d ∈ K)) (mix K d (.var i) σ τ) := by
      simp only [Goal,mix,decide_eq_true_eq]
      split
      · exact c
      · have s := r (fun i => i) g
        rw [ren_id] at s
        exact s
    refine ⟨?_,fun _ _ _ => ⟨m,o,b⟩⟩
    intro l
    cases l
    exact fun m _ q _ => base m b q
  | @con Γ a i =>
    rcases (show Allowed [] a i from u) with e | ⟨k,rfl,rfl⟩
    · cases e
    have b (m : Ty.atom k ∈ P.palette) (q : Bool) :
        Goal P j q (mix K d (.con 0 : Tm Γ (.atom k)) σ τ) := by
      cases q
      · exact fun _ => pack z g m .con
      · exact pack z g m .con
    exact ⟨fun _ m _ q _ => b m q,fun _ m _ => ⟨m,by change 1 ≤ 4; decide,b m _⟩⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l m o q w
    cases l with
    | lam l =>
      obtain ⟨ma,mb⟩ := palette_closed m
      obtain ⟨oa,ob⟩ := Nat.max_le.mp o
      cases q with
      | true =>
        have f : (higher (a :: Δ)).length + fee P K d + Charge true b ≤ n := by
          rw [higher_cons]
          simp only [Charge,ite_true,Ty.arity] at w ⊢
          cases a <;> simp only [charge] <;> omega
        have v : Room P n (a :: Δ) := ⟨extendCtx g.1 ma,by omega⟩
        have p : Pair P n j (slift (b := a) σ) (slift (b := a) τ) := by
          have e (ν : Sub Γ Δ) : @slift Γ Δ a ν =
              @push _ _ a (.var .vz) (fun i => ren shift (ν i)) := by
            funext _ i; cases i <;> rfl
          rw [e,e]
          intro _ i; exact add z h shift ma (by omega) (pack z v ma (.var .vz)) i
        exact bind z g m ((ih u _ _ p v d).1 l mb ob true f)
      | false =>
        change Red P j (a ⇒ b) _
        rw [Red]
        intro Ξ ρ k e s r
        have v : Room P n Ξ := ⟨k,Nat.le_trans e g.2⟩
        have c := (low z _ v ma).1 (by omega) r
        apply Red.conv _ (beta_mix t σ τ ρ s)
        exact (ih u _ _ (add z h ρ ma (by omega) c) v d).1 l mb ob false
          (by simp only [Charge,Bool.false_eq_true,ite_false] at w ⊢; omega)
  | @app Γ a b f s l r =>
    have step (p : Head (.app f s)) (m : Ty.atom b.result ∈ P.palette)
        (w : (higher Δ).length + fee P K d ≤ n) :
        b ∈ P.palette ∧ b.order ≤ 4 ∧
          Goal P j (decide (d ∈ K)) (mix K d (.app f s) σ τ) := by
      cases p with
      | app hf hs =>
        obtain ⟨mf,o,c⟩ := (l u.1 σ τ h g d).2 hf m w
        obtain ⟨ma,mb⟩ := palette_closed mf
        obtain ⟨oa,ob⟩ := Nat.max_le.mp o
        have e := pay P K d
        have amax : a.arity ≤ block P := le_peak (List.mem_map.mpr ⟨_,ma,rfl⟩)
        have v := (r u.2 σ τ h g (d+1)).1 hs ma (by omega) (decide (d ∈ K))
          (by simp only [Charge,decide_eq_true_eq]; by_cases hk : d ∈ K <;> simp [hk] at e ⊢ <;> omega)
        refine ⟨mb,ob,?_⟩
        simp only [Goal,mix,decide_eq_true_eq] at c v ⊢
        by_cases hk : d ∈ K <;> simp only [hk,ite_true,ite_false] at c v ⊢
        · exact combine z g mf c v
        · exact Red.apply c g.1 v
    refine ⟨?_,step⟩
    intro p
    cases p with
    | base p =>
      intro m _ q w
      exact base m (step p m (by omega)).2.2 q

end Matching.OnceFive
