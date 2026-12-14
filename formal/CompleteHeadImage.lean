import CompleteHeadHoles

namespace Matching.CompleteHead
open Visibility

abbrev Keep (Γ Δ : Ctx) := ∀ {a}, Var Γ a → Option (Var Δ a)
variable {Γ Δ : Ctx} {a b : Ty} {r : Kinds Γ} {e : Envs Γ} {ι : Keep Γ Δ}

def exclude : Keep Γ [] := fun _ => none
def descend (ι : Keep Γ Δ) : Keep (a :: Γ) (a :: Δ)
  | _, .vz => some .vz
  | _, .vs x => (ι x).map Var.vs

/-- Retain internal binders. A whole rigid application may be
erased, even if other unknowns occur inside its arguments. -/
def image : {Γ Δ : Ctx} → {a : Ty} → Kinds Γ → Keep Γ Δ → Tm Γ a → Option (Tm Δ a)
  | _, Δ, a, r, ι, .var x =>
    if neutral (r x) then some (spare Δ a) else (ι x).map Tm.var
  | _, Δ, a, _, _, .con _ => some (spare Δ a)
  | _, _, _, r, ι, .lam t => (image (moreKinds r false) (descend ι) t).map Tm.lam
  | _, Δ, a, r, ι, .app f t =>
    if neutral (kind r f) then some (spare Δ a) else
      (image r ι f).bind fun u => (image r ι t).map (Tm.app u)

def Matches (ι : Keep Γ Δ) (e : Envs Γ) (n : Nat) (d : Assignment Tree Δ) :=
  ∀ {b} (x : Var Γ b) (y : Var Δ b), ι x = some y →
    Safe b (fun j => e j x) ∧ e (some n) x = d y

def Projects (r : Kinds Γ) (t : Tm Γ a) (e : Envs Γ) :=
  ∀ {Δ} (ι : Keep Γ Δ) (u : Tm Δ a), image r ι t = some u →
    ∀ v : Tm Δ a, covers (code u) (code v) = true →
    ∀ (n : Nat) (d : Assignment Tree Δ), Matches ι e n d →
      Safe a (altered (Interpreted t e) n (eval rigid d v))

theorem matches_more {n : Nat} {d : Assignment Tree Δ} (h : Matches ι e n d)
    {v : Family a} (g : Safe a v) :
    Matches (descend ι) (fun j => extend (v j) (e j)) n (extend (v (some n)) d) := by
  intro _ i y eq
  cases i with
  | vz => cases eq; exact ⟨g,rfl⟩
  | vs x =>
    simp only [descend,Option.map_eq_some_iff] at eq
    obtain ⟨z,q,rfl⟩ := eq
    exact h x z q

theorem project_var (x : Var Γ a) (g : Given r e) : Projects r (.var x) e := by
  intro Δ ι u eq out co n d m
  simp only [image] at eq
  split at eq
  · next h =>
    have v : Grant (r x) (fun j => e j x) := g x
    cases q : r x with
    | rigid =>
      rw [q] at v
      exact exception v n _
    | localVar | unknown => rw [q] at h; cases h
  · obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain rfl := covers_var co
    obtain ⟨v,z⟩ := m x y q
    have eq' : altered (Interpreted (.var x) e) n (eval rigid d (.var y)) =
        (fun j => e j x) := by
      funext j
      unfold altered
      split
      · next eq => subst j; exact z.symm
      · rfl
    rw [eq']
    exact v

theorem project_lam {t : Tm (a :: Γ) b} (h : ∀ v : Family a, Safe a v →
    Projects (moreKinds r false) t (fun j => extend (v j) (e j))) :
    Projects r (.lam t) e := by
  intro Δ ι u eq out co n d m
  obtain ⟨s,q,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨w,rfl,c⟩ := covers_lam co
  rw [Safe]
  intro v g
  have eq' : (fun j => altered (Interpreted (.lam t) e) n (eval rigid d (.lam w)) j (v j)) =
      altered (Interpreted t (fun j => extend (v j) (e j))) n
        (eval rigid (extend (v (some n)) d) w) := by
    funext j
    unfold altered
    split
    · next eq => subst j; rfl
    · rfl
  rw [eq']
  exact h v g _ _ q w c n _ (matches_more m g)

end Matching.CompleteHead
