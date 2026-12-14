import VisitMinimum

namespace Matching.Visit

open Positive (Args fill)

def move (ρ : Ren Γ Δ) : {a : Ty} → Args Γ a → Args Δ a
  | _, .stop => .stop
  | _, .more t l => .more (ren ρ t) (move ρ l)

def run (ρ : Ren Γ Δ) (g : Tm Γ (a ⇒ b)) (s : Args Γ b) (u : Tm Δ a) :=
  fill (move ρ s) (.app (ren ρ g) u)

def fixed (g : Tm Γ (a ⇒ b)) (s : Args Γ b) : Tm Γ (a ⇒ .atom b.result) :=
  .lam (run shift g s (.var .vz))

variable {Γ Δ : Ctx} {a b : Ty} {ρ : Ren Γ Δ} {A : Sig}

theorem pass (ρ : Ren Γ Δ) (u : Tm Δ a) (t : Tm Γ b) :
    sub (single u) (ren (rlift ρ) (ren shift t)) = ren ρ t := by
  rw [ren_ren,sub_ren]
  exact (sub_ren t ρ vars).symm.trans (sub_id _)

theorem pass_fill (ρ : Ren Γ Δ) (u : Tm Δ a) (s : Args Γ b) (v : Tm (a :: Γ) b) :
    sub (single u) (ren (rlift ρ) (fill (move shift s) v)) =
      fill (move ρ s) (sub (single u) (ren (rlift ρ) v)) := by
  induction s with
  | stop => rfl
  | more t s ih => exact (ih (.app v (ren shift t))).trans (by rw [ren,sub,pass]; rfl)

theorem job (ρ : Ren Γ Δ) (g : Tm Γ (a ⇒ b)) (s : Args Γ b) (u : Tm Δ a) :
    Conv (.app (ren ρ (fixed g s)) u) (run ρ g s u) := by
  unfold fixed run
  rw [ren]
  refine (Conv.beta _ _).trans ?_
  rw [pass_fill,ren,sub,pass]
  exact .refl _

theorem head_fill {d : Ty} (s : Args Δ d) (x : Tm Δ d)
    (l : Long (fill s x)) (v : Uses A (fill s x)) : Head x ∧ Uses A x := by
  induction s with
  | stop => cases l; exact ⟨by assumption,v⟩
  | more _ _ ih =>
    obtain ⟨k,h⟩ := ih _ l v
    exact ⟨(parts (q := false) k).1,h.1⟩

theorem expand {g : Tm Δ b} {s : Args Δ b} (l : Long (fill s g)) (v : Uses A (fill s g))
    {f : Tm Δ b} (w : Head f) (c : Uses A f) :
    Long (fill s f) ∧ Uses A (fill s f) ∧
      size g ≤ size (fill s g) ∧ size (fill s f) + size g = size (fill s g) + size f := by
  induction s with
  | stop =>
    exact ⟨.base w,c,Nat.le_refl _,Nat.add_comm _ _⟩
  | more t s ih =>
    have b := head_fill s (.app g t) l v
    obtain ⟨_,y⟩ := parts (q := false) b.1
    obtain ⟨e,p,h,q⟩ := ih l v (Head.app w y) ⟨c,b.2.2⟩
    rw [both_sizes] at h
    rw [both_sizes,both_sizes] at q
    have a : size g ≤ size (fill s (.app g t)) := by omega
    have b : size (fill s (.app f t)) + size g = size (fill s (.app g t)) + size f := by omega
    exact ⟨e,p,a,b⟩

end Matching.Visit
