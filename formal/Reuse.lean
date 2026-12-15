import PathCost

namespace Matching.Reuse
open Ground Visibility

variable {P : Problem} {Γ : Ctx} {a b : Ty} {K m k d : Nat} {r : Roles Γ}

def ceiling (P : Problem) (K : Nat) := peak (P.palette.map (fun a => (rates K a).1))

theorem ceiling_le (h : a ∈ P.palette) : (rates K a).1 ≤ ceiling P K :=
  le_peak (List.mem_map.mpr ⟨a,h,rfl⟩)

def reserve (P : Problem) (K k d : Nat) (r : Roles Γ) (t : Tm Γ a) :=
  tally t (labels K r) + (k-d) * ceiling P K

def HeadCost (P : Problem) (K k d : Nat) (r : Roles Γ) (t : Tm Γ a) :=
  expense (prune (some k) r false d t).2 ≤ reserve P K k d r t

def GoalCost (P : Problem) (K k d : Nat) (r : Roles Γ) (q : Bool) (t : Tm Γ a) :=
  expense (prune (some k) r q d t).1 ≤ reserve P K k d r t + (rates K a).1

theorem base {i : Nat} {t : Tm Γ (.atom i)} (h : Head t) (q : Bool) (le : d ≤ k)
    (step : Visibility.next d (fixed r t) ≤ k → HeadCost P K k d r t) :
    GoalCost P K k d r q t := by
  unfold GoalCost
  rw [at_base h]
  split
  · exact Nat.zero_le _
  · next ne =>
    have l : Visibility.next d (fixed r t) ≤ k := by
      unfold Visibility.next
      split
      · next yes =>
        have p : k ≠ d := fun e => ne ⟨yes,congrArg some e⟩
        omega
      · exact le
    exact Nat.le_trans (step l) (Nat.le_add_right _ _)

theorem descend (f : Tm Γ (a ⇒ b)) (s : Tm Γ a) (h : Head f) (m : a ∈ P.palette)
    (le : Visibility.next d (fixed r f) ≤ k) :
    reserve P K k (Visibility.next d (fixed r f)) r s + (rates K a).1 ≤
      reserve P K k d r (.app f s) := by
  unfold reserve
  rw [tally]
  refine Nat.le_trans ?_ (Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_refl _))
  cases e : fixed r f with
  | false =>
    have z := enter (K := K) f h r e
    simp only [Visibility.next,Bool.false_eq_true,ite_false]
    omega
  | true =>
    rw [e] at le
    have p := ceiling_le (K := K) m
    have eq : k - d = (k - Visibility.next d true) + 1 := by
      change d + 1 ≤ k at le
      change k - d = (k - (d+1)) + 1
      omega
    rw [eq,Nat.succ_mul]
    omega

theorem combine {u v w f g h c : Nat} (p : u ≤ v + c + w)
    (z : v + f + w ≤ g + h) : u + f ≤ g + c + h := by omega

theorem bound (t : Tm Γ a) (mnu : Admitted (problemMenu P m) t) (r : Roles Γ)
    (q : Bool) (l : Limited K r q t) (k d : Nat) :
    (Long t → d ≤ k → GoalCost P K k d r q t) ∧
    (Head t → Visibility.next d (fixed r t) ≤ k → HeadCost P K k d r t) := by
  induction t generalizing q d with
  | var i =>
    refine ⟨?_,fun _ _ => Nat.zero_le _⟩
    intro h le
    cases h
    exact base (.var _) q le (fun _ => Nat.zero_le _)
  | con i =>
    refine ⟨?_,fun _ _ => Nat.zero_le _⟩
    intro h le
    cases h
    exact base (.con _) q le (fun _ => Nat.zero_le _)
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro h le
    cases h with
    | lam ht =>
      have p := (ih mnu.2 (more r q) q l.2 d).1 ht le
      have z := introBound (K := K) t r q l.1
      unfold GoalCost reserve at p ⊢
      rw [prune]
      change expense (prune (some k) (more r q) q d t).1 + charge a ≤ _
      exact combine p z
  | @app Γ a b f s ihf ihs =>
    have step : Head (.app f s) → Visibility.next d (fixed r f) ≤ k →
        HeadCost P K k d r (.app f s) := by
      intro h le
      cases h with
      | app hf hs =>
        have p := (ihf mnu.2.1 r false l.1 d).2 hf le
        have z := (ihs mnu.2.2 r (fixed r f) l.2 _).1 hs le
        unfold HeadCost
        rw [prune]
        refine Nat.max_le.mpr ⟨Nat.le_trans p ?_, Nat.le_trans z
          (descend f s hf (menu_type mnu.2.2) le)⟩
        unfold reserve
        rw [tally]
        exact Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_refl _)
    refine ⟨?_,step⟩
    intro h le
    cases h with
    | base u => exact base u q le (step u)

theorem vacant (t : Tm Γ a) (e : Labels Γ) (h : ∀ {b} (i : Var Γ b), e i = 0) :
    label t e = 0 ∧ tally t e = 0 := by
  induction t with
  | var i => exact ⟨h i,rfl⟩
  | con => exact ⟨rfl,rfl⟩
  | lam t ih =>
    refine ⟨rfl,(ih (addLabel e 0) ?_).2⟩
    intro b i
    cases i with
    | vz => rfl
    | vs j => exact h j
  | app u t ihu iht =>
    obtain ⟨x,y⟩ := ihu e h
    exact ⟨x,by simp [tally,x,y,(iht e h).2,tick]⟩

def free : Fees := ⟨fun _ => 0,fun _ => 0⟩

theorem freeArity (a : Ty) : Visibility.arity free a = 0 := by
  induction a <;> simp_all [Visibility.arity,free]

theorem allAllowed (a : Ty) (q : Bool) : allowed free q a := by
  induction a generalizing q with
  | atom => exact trivial
  | arr a b ha hb =>
    cases q with
    | false => exact ⟨by rw [freeArity]; exact Nat.le_refl _, ha _, hb _⟩
    | true => exact ⟨ha _,hb _⟩

def budget (P : Problem) (K : Nat) :=
  (heads (nf P.rhs) + 1) * ceiling P K

theorem component (t : Tm [] a) (l : Long t) (u : Uses P.alphabet t)
    (h : Limited K closedRoles false t) (p : a ∈ P.palette)
    (hk : k ≤ heads (nf P.rhs)) :
    Long (layer t (some k)) ∧ Uses P.alphabet (layer t (some k)) ∧
      expense (layer t (some k)) ≤ budget P K := by
  have c : RoleOK P free closedRoles := ⟨by simp,fun {_} i => nomatch i⟩
  obtain ⟨lt,ut,_⟩ := (prune_weight P free k t closedRoles c u 0).1 l p false
    (fun _ => allAllowed _ _) (Nat.zero_le _)
  refine ⟨lt,ut,?_⟩
  have mnu := (binder_menu (n := height t) t u (by simp) (by simp)).1 l p
  have b := (bound t mnu closedRoles false h k 0).1 l (Nat.zero_le _)
  unfold GoalCost reserve at b
  rw [(vacant t _ (by intro _ i; cases i)).2,Nat.zero_add,Nat.sub_zero] at b
  unfold budget
  rw [Nat.succ_mul]
  exact Nat.le_trans b (Nat.add_le_add (Nat.mul_le_mul_right _ hk) (ceiling_le p))

def HasBound (P : Problem) (K : Nat) := ∃ σ, Solves P σ ∧
  ∀ {a} (x : Var P.unknowns a), Long (σ x) ∧ Uses P.alphabet (σ x) ∧
    Limited K closedRoles false (σ x)

theorem affordable (h : HasBound P K) : Affordable P (budget P K) := by
  obtain ⟨σ,s,g⟩ := h
  obtain ⟨k,z,q⟩ := layer_solution s (fun i => (g i).1)
  refine ⟨_,q,?_⟩
  intro a x
  have p : a ∈ P.palette := List.mem_flatMap.mpr
    ⟨a,List.mem_append_left _ x.mem,a.mem_pieces⟩
  exact component _ (g x).1 (g x).2.1 (g x).2.2 p z

def decideWith (P : Problem) (K : Nat) := search P (limit P (budget P K))

theorem decideWith_iff (h : Solvable P → HasBound P K) :
    decideWith P K = true ↔ Solvable P :=
  ⟨search_sound,fun s => search_iff.mpr (within (affordable (h s)))⟩

end Matching.Reuse
