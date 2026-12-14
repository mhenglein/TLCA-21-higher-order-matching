import ProfileCost

/-! Apply the estimate to an entire answer, then choose representatives
for all the unknowns of a problem simultaneously. -/
namespace Matching.Profile

open Visibility (weight allowed fixed prune Roles more heads layer largest)
open Ground (Affordable expense)

def FundedAt (A : Scheme) (r : Nat → Nat) : Ty → Prop
  | .atom _ => True
  | .arr a b => Funded r false (A a) ∧ FundedAt A r b

variable {P : Problem} {r : Nat → Nat} {A : Scheme} {L : List Nat}
    {k : Nat} {a : Ty} {Γ : Ctx}

theorem root (L : List Nat) (k : Nat) (t : Tm Γ a) (s : Roles Γ) (p : Labels Γ)
    (c : Context P r s p) (g : Uses P.alphabet t) (l : Long t)
    (m : a ∈ P.palette) (w : FundedAt A r a) :
    Small P.alphabet (fuel P r L k 0 0 + weight (countFunctions r) a)
      (prepare A (enable L) p (prune (some k) s false 0 t).1) := by
  induction a generalizing Γ with
  | atom i =>
    have eq (u : Tm Γ (.atom i)) : prepare A (enable L) p u = change (enable L) p 0 u :=
      by cases u <;> rfl
    rw [eq]
    exact (bound L k t s p c g 0 0).1 l m false (fun _ => trivial) (Nat.zero_le _)
  | arr a b _ ih =>
    cases l with
    | lam lt =>
      obtain ⟨u,v⟩ := palette_closed m
      exact lambda (P := P) (ih _ _ _ (enter c u w.1) g lt v w.2)

def stock (P : Problem) := peak (P.unknowns.map (cap (frame P.rhs)))

def budget (P : Problem) (r : Nat → Nat) :=
  (heads (nf P.rhs) + stock P + 1) * largest P (countFunctions r)

theorem saved {t : Tm [] a} (m : a ∈ P.unknowns) (w : FundedAt A r a)
    (g : Uses P.alphabet t) (l : Long t) (h : k ≤ heads (nf P.rhs))
    (z : L.length ≤ cap (frame P.rhs) a) :
    Small P.alphabet (budget P r) (trim A (enable L) (layer t (some k))) := by
  have mem : a ∈ P.palette :=
    List.mem_flatMap.mpr ⟨a,List.mem_append_left _ m,a.mem_pieces⟩
  have c : Context P r Visibility.closedRoles initial := ⟨by simp,by intro _ x; cases x⟩
  apply (root L k t _ _ c g l mem w).weaken
  have d : left L 0 ≤ stock P := Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_trans z (le_peak (List.mem_map.mpr ⟨_,m,rfl⟩)))
  unfold budget fuel
  rw [Nat.sub_zero,Nat.succ_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ d))
    (Visibility.weight_le _ mem)

theorem afford (ok : ∀ b, Permitted (CallFocus.target P) (A b))
    (h : ∀ a ∈ P.unknowns, FundedAt A r a) (s : Solvable P) :
    Affordable P (budget P r) := by
  obtain ⟨_,hit⟩ := (eventually P).mp s
  obtain ⟨σ,e,g⟩ := search_iff.mp hit
  obtain ⟨k,hk,v⟩ := Visibility.layer_solution e (fun i => (g i).1)
  let F := frame P.rhs
  have choose {a} (x : Var P.unknowns a) : ∃ u : Tm [] a,
      Rel F (CarriesAll F (CallFocus.target P)) a (F.denote (layer (σ x) (some k))) (F.denote u) ∧
      Long u ∧ Uses P.alphabet u ∧ expense u ≤ budget P r := by
    obtain ⟨l,b,_⟩ := g x
    obtain ⟨M,w,q⟩ := select (layer (σ x) (some k)) ok F
    obtain ⟨u,c,p,t,o⟩ := saved x.mem (h a x.mem) b l hk w
    have eq : F.denote (trim A (enable M) (layer (σ x) (some k))) = F.denote u :=
      c.semantic _ _
    rw [eq] at q
    exact ⟨u,q,p,t,o⟩
  let τ : Candidate P := fun x => Classical.choose (choose x)
  exact ⟨τ,replace v (fun x => (Classical.choose_spec (choose x)).1),
    fun x => (Classical.choose_spec (choose x)).2⟩

end Matching.Profile
