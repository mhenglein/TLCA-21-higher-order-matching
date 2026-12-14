import ProfileMask

/-! A closed replacement can take the place of any erased input
that it covers on the selected tests. The argument is independent
of the particular support and of other changes. -/
namespace Matching.Profile

open CallCode

def SameArgs (D : Closed) (F : Frame) : (a : Ty) → F.Value a → F.Value a → Prop
  | .atom i, x, y => CarriesAll F D i x y
  | .arr a b, f, g => ∀ x, Real F a x → SameArgs D F b (f x) (g x)

def Replaces (D : Closed) (F : Frame) (a : Ty) (w : F.Value a) :=
  ∀ y, Real F a y → Pure F a y → SameArgs D F a y w

variable {F : Frame} {D : Closed} {a : Ty} {Γ : Ctx}

theorem extend_safe {u v : Family F a} (p : Safe D F a u)
    (start : u full = v full) (h : ∀ m, SameArgs D F a (u m) (v m)) :
    Safe D F a v := by
  induction a with
  | atom i =>
    intro n c t e
    change F.read (v full) n = some c at e
    rw [← start] at e
    obtain ⟨L,w,r⟩ := p n c t e
    exact ⟨L,w,fun m z => h m n c t (r m z)⟩
  | arr a b _ ih =>
    intro x hx s
    exact ih (p x hx s) (congrFun start (x full)) (fun m => h m _ (hx m))

theorem same {u : F.Value a} (p : Real F a u) (D : Closed) : SameArgs D F a u u := by
  induction a with
  | atom _ => exact fun _ _ _ h => h
  | arr _ _ _ ih => exact fun _ h => ih (p.ap h)

theorem switched {x y : F.Value a} (p : Real F a x) (r : Replaces D F a y) (j : Nat) :
    Safe D F a (swap j x y) := by
  obtain ⟨z,h,g,q⟩ := companion p D j
  refine extend_safe q rfl ?_
  intro m
  cases e : m j
  · simpa [swap,e] using r z h g
  · simpa [swap,e] using same p D

def plug (i : Nat) : (k : Nat) → Tm Γ (Callback i k) → Tm Γ (.atom i)
  | 0, w => w
  | k+1, w => plug i k (.app w (.lam (.var .vz)))

def defaultRelay (i k : Nat) : Tm Γ (Relay i k) := .lam (plug i k (.var .vz))

theorem runs (F : Frame) (i k : Nat) (w : Tm Γ (Callback i k)) (e : Assignment F.Base Γ) :
    eval F.interp e (plug i k w) = fill F i k (eval F.interp e w) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _

theorem defaults (F : Frame) (i k : Nat) (e : Assignment F.Base Γ) :
    eval F.interp e (defaultRelay i k) = fill F i k := by
  funext w
  exact runs F i k (.var .vz) (extend w e)

def Low (D : Closed) (i : Nat) := ∀ n c, D.test i n c → OrderWord.ht c ≤ 2 ∨ ∃ t, c = .lam t

theorem replaces {i : Nat} (l : Low D i) (F : Frame) (k : Nat) :
    Replaces D F (Relay i k) (fill F i k) := by
  intro _ _ p _ h n c m
  rcases l n c m with b | ⟨t,rfl⟩
  · exact relay p h b
  · exact lambda_token p h

end Matching.Profile
