import ProfilePair

/-! Two invariants for unary inputs. On a leaf, the reflected ground
value is forced at every slot. Away from leaves, a changed two-level
observation comes from that observation or a leaf on the input. -/
namespace Matching.Profile

open OrderWord Star

variable {F : Frame} {i n : Nat} {c : Code}

abbrev ground (F : Frame) (p : Option Code) : F.Base 0 := F.clip (fun _ => p)

theorem silent (F : Frame) (n : Nat) (c : Code) : F.read (ground F none) n ≠ some c :=
  fun e => by cases ((F.clipped _ _ _).mp e).2.1

def One (F : Frame) (c : Code) (y : F.Base 0) :=
  y = ground F (some c) ∨ y = ground F none

def Starts (F : Frame) (n : Nat) (c : Code) : Rule F := fun _ x y =>
  F.read x n = some c → One F c y

theorem first (F : Frame) (n : Nat) (l : ht c ≤ 1) :
    Bridge F (Starts F n c) (short 0) (fun _ s t => s n = some c → t = fun _ => some c) where
  out := by
    intro _ _ _ _ _ a p
    exact False.elim (Nat.not_le_of_gt (positive a) p)
  clip := by
    intro _ x y h e
    exact .inl (congrArg F.clip (h ((F.clipped x _ _).mp e).2.1))
  start := by rintro _ p rfl; rfl
  more := by
    intro _ a s _ u _ _ _ e
    dsimp only at e
    cases b : s n with
    | none => rw [b] at e; cases e
    | some f =>
      cases r : u n with
      | none => rw [b,r] at e; cases e
      | some w =>
        rw [b,r] at e
        cases e
        rw [ht] at l
        have h := positive f
        omega

theorem uniform {z : F.Base i} (p : Real F (.atom i) z)
    (l : ht c ≤ 1) (e : F.read z n = some c) : z = ground F (some c) := by
  rcases p.self (first F n l).fixed e with a | a
  · exact a
  · exact False.elim (silent _ _ _ (a ▸ e))

def IsLeaf (F : Frame) (x : F.Base 0) :=
  ∃ m t, ht t ≤ 1 ∧ F.read x m = some t

def Avoid (F : Frame) (n : Nat) (c : Code) (x : F.Base 0) :=
  ¬ IsLeaf F x ∧ F.read x n ≠ some c

def Away (F : Frame) (n : Nat) (c : Code) : Rule F := fun i x y =>
  CarriesAll F (short 1) i x y ∧
  (F.read x n = some c → F.read y n = some c ∨ IsLeaf F y)

theorem second (F : Frame) (n : Nat) (l : ht c ≤ 2) :
    Bridge F (Away F n c) (short 1) (Printed (short 2)) where
  out := fun _ _ _ p => p.1
  clip := by
    intro i x y h
    have k := (direct F (short 2)).clip i x y h
    exact ⟨fun j t m => k j t (Nat.le_trans m (by decide)),fun e => .inl (k n c l e)⟩
  start := fun _ _ _ _ _ e => e
  more := by
    intro j a s t u v h k m d e z
    dsimp only at z ⊢
    cases b : s m with
    | none => rw [b] at z; cases z
    | some f =>
      cases r : u m with
      | none => rw [b,r] at z; cases z
      | some w =>
        rw [b,r] at z
        cases z
        change ht (.app a f w) ≤ 2 at e
        rw [ht] at e
        rw [h m f (show ht f ≤ 2 by omega) b,k m w (show ht w ≤ 1 by omega) r]
        rfl

theorem avoid_step {g : F.Value (U i)} (p : Real F (U i) g) (l : ht c ≤ 2)
    (ok : Avoid F n c (g (ground F none))) :
    Rel F (Away F n c) (U i) g (fun a => a) := by
  intro x y hx _ e
  have b : Real F (.atom i) (ground F none) := .symbol (.atom i) none
  constructor
  · intro j t m w
    have d : F.read (g (ground F none)) j ≠ some t :=
      fun k => ok.1 ⟨j,t,m,k⟩
    obtain ⟨r,u,a,v,_⟩ := transmit p hx b (withTop 0 j t m) (.inr ⟨rfl,rfl⟩) w d
    rcases a with a | ⟨rfl,rfl⟩
    · exact False.elim (Nat.not_le_of_gt (positive u) a)
    · exact e.1 _ _ m v
  · intro w
    obtain ⟨r,u,a,v,_⟩ := transmit p hx b (withTop 1 n c l) (.inr ⟨rfl,rfl⟩) w ok.2
    rcases a with a | ⟨rfl,rfl⟩
    · exact .inr ⟨r,u,a,e.1 _ _ a v⟩
    · exact e.2 v

end Matching.Profile
