import AllContexts

/-! A sufficient test for the unrestricted problem. Only the number
    of live functions in an interval invisible to every successful
    context remains to be bounded. -/
namespace Matching.Frontier
open StretchWidth Visibility

variable {P : Problem} {σ : Candidate P} {a : Ty} {x : Var P.unknowns a} {k : Nat}

def Pass (P : Problem) (σ : Candidate P) (x : Var P.unknowns a)
    (k : Nat) (C : Scope (alphabet P) [] a) :=
  check k C closedRoles false none (σ x) = true

theorem stronger {C D : Scope (alphabet P) [] a}
    (h : Detect C D (σ x)) (p : Pass P σ x k C) : Pass P σ x k D :=
  transfer _ _ (Nat.le_refl _) ⟨Nat.le_refl _,fun _ => rfl⟩ h p

theorem batch_detect {ws vs : List (Trial P)} (h : Complete P σ x ws)
    (p : ∀ v ∈ vs, Works P σ v) :
    Detect (batch P σ x vs) (batch P σ x ws) (σ x) :=
  fun t u l r e => (equal_batch P σ x vs t u).mpr
    (fun v m => h.2 v (p v m) t u l r e)

def Enough (P : Problem) (σ : Candidate P) (x : Var P.unknowns a) (k : Nat) :=
  ∃ vs, (∀ v ∈ vs, Works P σ v) ∧ Pass P σ x k (batch P σ x vs)

theorem all_iff {ws : List (Trial P)} (h : Complete P σ x ws) :
    Enough P σ x k ↔ Pass P σ x k (batch P σ x ws) := by
  constructor
  · rintro ⟨_,p,w⟩
    exact stronger (batch_detect h p) w
  · exact fun w => ⟨_,h.1,w⟩

theorem one_test {v : Trial P} (p : Works P σ v)
    (h : Pass P σ x k (varying P σ x v)) : Enough P σ x k := by
  refine ⟨[v],fun u m => ?_,stronger ?_ h⟩
  · exact (List.mem_singleton.mp m).symm ▸ p
  · exact fun _ _ _ _ e => (Code.app.inj e).2.1

def Tested (P : Problem) (k : Nat) :=
  ∃ σ : Candidate P, Solves P σ ∧ ∀ {a} (i : Var P.unknowns a),
    Long (σ i) ∧ Enough P σ i k

theorem direct (h : AtMost P k) : Tested P k := by
  obtain ⟨σ,p,w⟩ := h
  exact ⟨σ,p,fun i => ⟨(w i).1,one_test (v := P.lhs) p.same_nf (w i).2⟩⟩

def maxTests (P : Problem) :=
  peak (P.unknowns.map (fun a => (pairs P a).rows.length))

def localBound (P : Problem) (k : Nat) := maxTests P * size P * k + k

theorem grow {Γ : Ctx} {m n : Nat} (t : Tm Γ a) (r : Roles Γ) (q : Bool)
    (s : Mark) (h : m ≤ n) (p : Local m r q s t) : Local n r q s t := by
  induction t generalizing q s with
  | var => exact Nat.le_trans p h
  | con => trivial
  | lam _ ih => exact ⟨Nat.le_trans p.1 h, ih _ _ _ p.2⟩
  | app _ _ l u => exact ⟨Nat.le_trans p.1 h, l _ _ _ p.2.1,u _ _ _ p.2.2⟩

theorem uniform (h : Tested P k) : StretchWidth.Within P (localBound P k) := by
  obtain ⟨σ,sol,w⟩ := h
  refine ⟨σ,sol,?_⟩
  intro a i
  obtain ⟨vs,d,c⟩ := finite P σ i
  let B := batch P σ i vs
  have p := (all_iff c).mp (w i).2
  have le : vs.length ≤ maxTests P := Nat.le_trans d
    (le_peak (List.mem_map.mpr ⟨_,i.mem,rfl⟩))
  have h : carried none none (σ i) ≤ B.rank * k := by
    have empty : Live.active (σ i) = [] := by simp [Live.active]
    simp [carried,empty]
  have l := lift _ B _ _ ⟨Nat.le_refl _,fun _ => rfl⟩ h p
  have extra : allowance (TargetAlphabet.marker (alphabet P)) k (B.see (σ i)) ≤
      localBound P k := by
    unfold B allowance
    rw [score_batch i c.1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)) _
  exact ⟨(w i).1,grow (σ i) _ _ _ extra l⟩

def decideAt (P : Problem) (k : Nat) := StretchWidth.solve P (localBound P k)

theorem enough (h : Tested P k) : decideAt P k = true := covers (uniform h)

theorem sound (h : decideAt P k = true) : Solvable P := StretchWidth.sound h

theorem via_tests (f : Problem → Nat) (h : ∀ P, Solvable P → Tested P (f P)) (P : Problem) :
    decideAt P (f P) = true ↔ Solvable P := ⟨sound,fun s => enough (h P s)⟩

end Matching.Frontier
