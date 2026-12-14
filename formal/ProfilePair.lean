import ProfileBasis

/-! Relations on ground outputs can use different conditions on
applications and on the arguments printed inside them. -/
namespace Matching.Profile

open CallCode

abbrev Span := Nat → Frame.PartialCode → Frame.PartialCode → Prop
abbrev Printed (D : Closed) : Span := fun i s t => ∀ n, Carries D i n (s n) (t n)
abbrev CarriesAll (F : Frame) (D : Closed) : Rule F := fun i x y =>
  Printed D i (F.read x) (F.read y)

structure Bridge (F : Frame) (R : Rule F) (D : Closed) (Q : Span) : Prop where
  out : ∀ i x y, R i x y → CarriesAll F D i x y
  clip : ∀ i x y, Q i x y → R i (F.clip x) (F.clip y)
  start : ∀ i p, Q i (fun _ => p) (fun _ => p)
  more : ∀ i a s t u v, Q i s t → Printed D a.result u v →
    Q i (fun n => Frame.combine a (s n) (u n)) (fun n => Frame.combine a (t n) (v n))

variable {F : Frame} {R : Rule F} {D : Closed} {Q : Span} {a : Ty}

theorem Bridge.view (B : Bridge F R D Q) (a : Ty) :
    (∀ x y, Rel F R a x y → Printed D a.result ((F.view a).down x) ((F.view a).down y)) ∧
    (∀ s t, Q a.result s t → Rel F R a ((F.view a).up s) ((F.view a).up t)) := by
  induction a with
  | atom i => exact ⟨B.out i,B.clip i⟩
  | arr a b ha hb =>
    constructor
    · intro f g p n c w e
      have r := ha.2 _ _ (B.start _ (some (.var n)))
      have h := hb.1 _ _ (p _ _ (.symbol _ _) (.symbol _ _) r) (n+1)
      simp only [Frame.view] at e ⊢
      obtain ⟨u,t,rfl⟩ := Option.map_eq_some_iff.mp e
      exact Option.map_eq_some_iff.mpr ⟨u,h _ (D.body w) t,rfl⟩
    · intro s t p x y _ _ q
      exact hb.2 _ _ (B.more _ a s t _ _ p (ha.1 x y q))

theorem Bridge.fixed (B : Bridge F R D Q) (a : Ty) (p : Option Code) :
    Rel F R a (tag F a p) (tag F a p) :=
  (B.view a).2 _ _ (B.start _ _)

theorem direct (F : Frame) (D : Closed) : Bridge F (CarriesAll F D) D (Printed D) where
  out := fun _ _ _ h => h
  clip := by
    intro _ x y p n c dc eq
    obtain ⟨l,q,w⟩ := (F.clipped _ _ _).mp eq
    exact (F.clipped _ _ _).mpr ⟨l,p _ _ dc q,w⟩
  start := fun _ _ _ _ _ h => h
  more := fun _ a _ _ _ _ p q n => CallCode.app D a (p n) (q n)

open OrderWord

def short (k : Nat) : Closed where
  test := fun _ _ c => ht c ≤ k
  body := by
    intro _ _ _ e
    rw [ht] at e
    omega
  parts := by
    intro _ _ _ _ _ e
    rw [ht] at e
    constructor <;> omega

theorem positive (c : Code) : 0 < ht c := by cases c <;> exact Nat.zero_lt_succ _

def withTop (k n : Nat) (c : Code) (low : ht c ≤ k + 1) : Closed where
  test := fun _ m t => ht t ≤ k ∨ m = n ∧ t = c
  body := by
    intro _ _ b e
    left
    rcases e with e | ⟨_,rfl⟩
    · rw [ht] at e; omega
    · rw [ht] at low; omega
  parts := by
    intro _ _ _ f x e
    have l := positive f
    have r := positive x
    rcases e with e | ⟨_,rfl⟩
    · rw [ht] at e; exact ⟨.inl (by omega),.inl (by omega)⟩
    · rw [ht] at low; exact ⟨.inl (by omega),.inl (by omega)⟩

theorem transmit {i n : Nat} {g : F.Value (Star.U i)} (p : Real F (Star.U i) g)
    {x y : F.Base i} (u : Real F (.atom i) x) (v : Real F (.atom i) y)
    (D : Closed) {c : Code} (l : D.test i n c)
    (e : F.read (g x) n = some c) (d : F.read (g y) n ≠ some c) :
    ∃ m t, D.test i m t ∧ F.read x m = some t ∧ F.read y m ≠ some t := by
  apply Classical.byContradiction
  intro no
  apply d
  have z := p.self (direct F D).fixed
  apply z x y u v _ n c l e
  intro m t h q
  exact Classical.byContradiction fun ne => no ⟨m,t,h,q,ne⟩

end Matching.Profile
