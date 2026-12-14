import CompleteHeadImage

namespace Matching.CompleteHead
open Visibility

variable {Γ : Ctx} {a b : Ty} {r : Kinds Γ} {e : Envs Γ} {f : Tm Γ (a ⇒ b)} {t : Tm Γ a}

theorem project_app (g : Grant (kind r f) (Interpreted f e)) (p : Projects r f e)
    (u : Requested (neutral (kind r f)) a (Interpreted t e))
    (s : neutral (kind r f) = false → Projects r t e) : Projects r (.app f t) e := by
  intro Δ ι v eq out co n d m
  simp only [image] at eq
  split at eq
  · next h =>
    cases q : kind r f with
    | rigid =>
      rw [q] at g u
      exact exception (bare_app g u) _ _
    | localVar | unknown => rw [q] at h; cases h
  · next h =>
    obtain ⟨x,q,w⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨y,z,rfl⟩ := Option.map_eq_some_iff.mp w
    obtain ⟨f',t',rfl,c,b⟩ := covers_app co
    have funSafe := p ι x q f' c n d m
    rw [Safe] at funSafe
    have eq' : altered (Interpreted (.app f t) e) n (eval rigid d (.app f' t')) =
        (fun j => altered (Interpreted f e) n (eval rigid d f') j
          (altered (Interpreted t e) n (eval rigid d t') j)) := by
      funext j
      unfold altered
      split <;> rfl
    rw [eq']
    exact funSafe _ (s (Bool.eq_false_iff.mpr h) ι y z t' b n d m)

def test (r : Kinds Γ) (t : Tm Γ a) : Slot a → Bool
  | none => true
  | some d =>
    match image r exclude t with
    | none => false
    | some u => covers (code u) (code d)

theorem tested {s : Slot a} (h : test r t s = true) (g : Safe a (Interpreted t e))
    (v : Projects r t e) : Accepts s (Interpreted t e) := by
  cases s with
  | none => exact accept_local g
  | some d =>
    simp only [test] at h
    split at h
    · cases h
    · next u im =>
      intro n
      exact v exclude u im d h n reflectVars (by intro _ _ y; cases y)

theorem grant_app (k : Kind (a ⇒ b)) (g : Grant k (Interpreted f e))
    (u : Requested (neutral k) a (Interpreted t e))
    (s : neutral k = false → Projects r t e)
    (m : test r t (slot k) = true) :
    Grant (rest k) (Interpreted (.app f t) e) := by
  cases k with
  | rigid => exact bare_app g u
  | localVar =>
    change Safe (a ⇒ b) (Interpreted f e) at g
    rw [Safe] at g
    exact g _ u
  | unknown p =>
    change Permits (a ⇒ b) p (Interpreted f e) at g
    rw [Permits] at g
    exact g _ (tested m u (s rfl))

end Matching.CompleteHead
