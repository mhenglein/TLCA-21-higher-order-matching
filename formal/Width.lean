import Thin

namespace Matching.Ground

open Saturation

def charge : Ty → Nat
  | .atom _ => 0
  | .arr _ _ => 1

def expense : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .var _ | _, _, .con _ => 0
  | _, a ⇒ _, .lam t => expense t + charge a
  | _, _, .app f s => max (expense f) (expense s)

variable {P : Problem} {n m : Nat} {Γ Δ : Ctx} {a b : Ty} {k : Bool} {K : Sig}

theorem higher_cons (a : Ty) (Γ : Ctx) :
    (higher (a :: Γ)).length = (higher Γ).length + charge a := by
  cases a <;> rfl

def widthCap (P : Problem) (n : Nat) :=
  let F := frame P.rhs
  n + peak ((problemMenu P n).map
    (fun p => (F.environments p.1).rows.length * capacity F p.2))

def Ready (P : Problem) (n : Nat) (Γ : Ctx) :=
  Γ ⊆ P.palette ∧ Γ.length ≤ widthCap P n

theorem fit {t : Tm Γ a} (c : Γ ⊆ P.palette) (l : (higher Γ).length ≤ n)
    (m : a ∈ P.palette) :
    ∃ Δ : Ctx, Ready P n Δ ∧ (higher Δ).length ≤ (higher Γ).length ∧
      ∃ (σ : Sub Γ Δ) (ρ : Ren Δ Γ),
        Simple σ ∧ Agree (frame P.rhs) t (ren ρ (sub σ t)) := by
  obtain ⟨Δ,g,h,d,σ,ρ,q,e⟩ := reduce_context (frame P.rhs) t
  have mem : (higher Γ,a) ∈ problemMenu P n :=
    menu_mem (fun _ i => c (higher_subset Γ i)) l m
  exact ⟨Δ,⟨fun _ p => c (g p),Nat.le_trans d
    (Nat.add_le_add l (le_peak (List.mem_map.mpr ⟨_,mem,rfl⟩)))⟩,h,σ,ρ,q,e⟩

theorem menu_type {t : Tm Γ a} (h : Admitted (problemMenu P n) t) :
    a ∈ P.palette := by
  have m : (Γ,a) ∈ problemMenu P n := by
    cases t with
    | var | con => exact h
    | lam | app => exact h.1
  obtain ⟨_,_,k⟩ := List.mem_flatMap.mp m
  obtain ⟨_,p,e⟩ := List.mem_map.mp k
  cases e
  exact p

theorem ren_shape (t : Tm Γ a) (ρ : Ren Γ Δ) (u : Uses K t) :
    Uses K (ren ρ t) ∧ depth (ren ρ t) = depth t ∧
      (Long t → Long (ren ρ t)) ∧ (Head t → Head (ren ρ t)) := by
  induction t generalizing Δ with
  | var x =>
    exact ⟨trivial,rfl,by intro h; cases h; exact .base (.var _),fun _ => .var _⟩
  | con i => exact ⟨u,rfl,by intro h; cases h; exact .base (.con _),fun _ => .con _⟩
  | lam t ih =>
    obtain ⟨g,d,l,_⟩ := ih (rlift ρ) u
    refine ⟨g,congrArg (· + 1) d,?_,by intro h; cases h⟩
    intro h
    cases h with
    | lam k => exact .lam (l k)
  | app f s ihf ihs =>
    obtain ⟨g,d,_,kf⟩ := ihf ρ u.1
    obtain ⟨j,p,ks,_⟩ := ihs ρ u.2
    have step : Head (.app f s) → Head (ren ρ (.app f s)) := by
      intro h
      cases h with
      | app l k => exact .app (kf l) (ks k)
    refine ⟨⟨g,j⟩,by simp only [ren,depth,d,p],?_,step⟩
    intro l
    cases l with
    | base h => exact .base (step h)

variable {F : Frame} {M : Menu}

/-- A row here records only the *root* judgement. A lambda can increase the
    uncompressed context by one before the induction packs its body again. -/
def Seen (K : Sig) (M : Menu) (n : Nat) (r : Row F) :=
  r.1 ∈ M ∧ ∃ u : Tm r.1.1 r.1.2, Form u r.2.1 ∧ Uses K u ∧ depth u ≤ n ∧
    behavior F u = r.2.2

theorem listed {r : Row F} (h : Seen K M n r) : r ∈ allRows F M := by
  rcases r with ⟨⟨Γ,a⟩,k,f⟩
  exact List.mem_flatMap.mpr ⟨_,h.1,List.mem_flatMap.mpr
    ⟨k,by cases k <;> simp,List.mem_map.mpr ⟨f,Table.covers _ _,rfl⟩⟩⟩

theorem growing {r : Row F} (h : Seen K M n r) : Seen K M (n+1) r := by
  obtain ⟨m,u,l,g,d,p⟩ := h
  exact ⟨m,u,l,g,Nat.le_succ_of_le d,p⟩

def Represents (F : Frame) (K : Sig) (j : Nat) (t : Tm Γ a) (k : Bool) :=
  ∃ u : Tm Γ a, Form u k ∧ Uses K u ∧ depth u ≤ j ∧ Agree F t u

theorem snap {j : Nat} (step : ∀ r : Row F, Seen K M (j+1) r → Seen K M j r)
    (mem : (Γ,a) ∈ M) (t : Tm Γ a) (l : Form t k) (g : Uses K t) (d : depth t ≤ j+1) :
    Represents F K j t k := by
  obtain ⟨_,u,q,p,h,e⟩ := step (row F t k) ⟨mem,t,l,g,d,rfl⟩
  change Tm Γ a at u
  refine ⟨u,q,p,h,?_⟩
  change behavior F u = behavior F t at e
  intro v w z
  change Eqv F a (behavior F t v) (behavior F u w)
  rw [e]
  exact itself F t _ _ z

end Matching.Ground
