import ProfileCopies

/-! A common replacement for every erased relay, uniform in the
number of unary arguments it can bind and in the number of calls. -/
namespace Matching.Profile

open OrderWord Star

variable {F : Frame} {i k n : Nat} {y : F.Value (Relay i k)}
  {w : F.Value (Callback i k)} {c : Code}

theorem only (p : Pure F (Relay i k) y) (h : Real F (Callback i k) w)
    (l : ht c ≤ 1) (e : F.read (fill F i k w) n = some c) : One F c (y w) := by
  apply p (One F c) (.inr rfl) w h
  refine backward h h (h.self (first F n l).fixed) ?_ (fun _ u => u e)
  intro g _ q x u _ hu r t
  exact q _ hu (r t)

theorem absent (p : Pure F (Relay i k) y) (h : Real F (Callback i k) w)
    (l : ht c ≤ 2) (e : Avoid F n c (fill F i k w)) : Avoid F n c (y w) := by
  have z : Avoid F n c (ground F none) := by
    refine ⟨?_,silent _ _ _⟩
    rintro ⟨m,t,_,eq⟩
    exact silent _ _ _ eq
  apply p (Avoid F n c) z w h
  refine forward h h (h.self (second F n l).fixed) ?_ ?_
  · intro g u q
    exact avoid_step u l (q _ (.symbol (.atom i) none) z)
  · intro x r
    refine ⟨?_,fun u => (r.2 u).elim e.2 e.1⟩
    rintro ⟨m,t,b,a⟩
    exact e.1 ⟨m,t,b,r.1 _ _ b a⟩

theorem relay (p : Pure F (Relay i k) y) (h : Real F (Callback i k) w)
    (l : ht c ≤ 2) (e : F.read (y w) n = some c) :
    F.read (fill F i k w) n = some c := by
  by_cases a : IsLeaf F (fill F i k w)
  · obtain ⟨m,t,b,r⟩ := a
    rw [uniform (fill_real h) b r]
    rcases only p h b r with u | u
    · rwa [u] at e
    · exact False.elim (silent F n c (u ▸ e))
  · exact Classical.byContradiction fun ne => (absent p h l ⟨a,ne⟩).2 e

/-- A lambda code cannot be constructed by a ground application.
Even allowing it as a fresh rigid token entails no height restriction. -/
def Exact (F : Frame) (n : Nat) (c : Code) : Rule F := fun _ x y =>
  F.read x n = some c → F.read y n = some c

theorem exact_lam (F : Frame) (n : Nat) (c : Code) :
    Bridge F (Exact F n (.lam c)) (short 0)
      (fun _ s t => s n = some (.lam c) → t n = some (.lam c)) where
  out := by
    intro _ _ _ _ _ a p
    exact False.elim (Nat.not_le_of_gt (positive a) p)
  clip := by
    intro _ x y h e
    obtain ⟨l,q,g⟩ := (F.clipped _ _ _).mp e
    exact (F.clipped _ _ _).mpr ⟨l,h q,g⟩
  start := fun _ _ p => p
  more := by
    intro _ _ s _ u _ _ _ e
    dsimp only at e
    cases b : s n <;> cases r : u n <;> rw [b,r] at e <;> cases e

theorem lambda_token (p : Pure F (Relay i k) y) (h : Real F (Callback i k) w)
    (e : F.read (y w) n = some (.lam c)) :
    F.read (fill F i k w) n = some (.lam c) := by
  apply Classical.byContradiction
  intro miss
  let S : Test F := fun x => F.read x n ≠ some (.lam c)
  have z : Stable F S (Callback i k) w := by
    refine forward h h (h.self (exact_lam F n c).fixed) ?_ (fun _ r hit => miss (r hit))
    intro g _ q x v hx _ r u
    exact r (Classical.byContradiction fun ne => q x hx ne u)
  exact p S (silent _ _ _) w h z e

end Matching.Profile
