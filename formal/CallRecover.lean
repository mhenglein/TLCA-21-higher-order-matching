import CallExpand

/-! Recover a term inside one bounded derivation. Only a direct
argument of an active input needs a sample bound. Constants and
readback probes are handled by following the successful syntax. -/
namespace Matching.CallSource

open Rows CallDemand

variable {P : Problem} {F : Frame} {K : Sig} {Γ : Ctx} {a b A : Ty} {d n k M : Nat}
  {h : 2 ≤ d} {hk : n ≤ k} {e : Env F n Γ} {v : Fin n → F.Value a}

/-- Follow an odd number of direct argument edges. -/
inductive Active (A : Ty) : Ty → Prop
  | first {t : Ty} : Domain t A → Active A t
  | more {u t b : Ty} : Active A u → Domain t u → Domain b t → Active A b

def Critical (A t : Ty) := ∃ u, Active A u ∧ Domain t u

theorem active_lower (z : Active A a) : a.order < A.order := by
  induction z with
  | first u => exact smaller u
  | more _ x y ih => exact Nat.lt_trans (smaller y) (Nat.lt_trans (smaller x) ih)

theorem critical_lower (z : Critical A a) : a.order + 2 ≤ A.order := by
  obtain ⟨_,p,r⟩ := z
  exact Nat.le_trans (Nat.succ_le_succ (smaller r)) (active_lower p)

def Marked (F : Frame) (A : Ty) (n : Nat) : Columns F n := fun t _ => Active A t

def Fit (P : Problem) (F : Frame) (h : 2 ≤ d) (A : Ty) (e : Env F n Γ) :=
  Γ ⊆ P.palette ∧ Model F P.alphabet h e ∧ Ready F (Marked F A n) e

theorem fit_pull (u : Fit P F h A e) {m : Nat} (s : Fin m → Fin n) :
    Fit P F h A (pull e s) := by
  refine ⟨u.1,fun i => u.2.1 (s i),?_⟩
  intro t x
  rcases u.2.2 x with r | ⟨f,z⟩
  · exact .inl r
  · exact .inr ⟨fun i => f (s i),fun i => z (s i)⟩

def Sample (P : Problem) (F : Frame) (h : 2 ≤ d) (A : Ty) (M k : Nat) :=
  ∀ {n} (_hm : n ≤ M) (hk : n ≤ k) {Γ} (e : Env F n Γ), Fit P F h A e →
    ∀ t, t ∈ P.palette → Critical A t → ∀ x, Admits F P.alphabet e t x (atBudget hk) →
      ¬ Supported F P.alphabet h e t x → ∃ j ≤ M, Missing F P.alphabet h e t x j

def Eligible (A a : Ty) := ∀ {t}, Domain t a → Active A t
def Spine (A a : Ty) := ∀ {t}, Domain t a → Critical A t

theorem eligible (p : Critical A a) : Eligible A a := by
  obtain ⟨_,u,r⟩ := p
  exact fun z => .more u r z

def Answer (F : Frame) (K : Sig) (h : 2 ≤ d) (A : Ty)
    (e : Env F n Γ) (a : Ty) (v : Fin n → F.Value a) :=
  (∀ p c, shows F a p v c → Built F K e a p c) ∧
  (Eligible A a → ∀ q c, (∀ i, Valid F K h a (q i) ∧ ask F a (v i) (q i) = some (c i)) →
    Serviced F K e a q c)

def Neutral (F : Frame) (K : Sig) (h : 2 ≤ d) (A : Ty)
    (e : Env F n Γ) (a : Ty) (v : Fin n → F.Value a) :=
  (Spine A a ∧ Supported F K h e a v) ∨
    ∃ s : Fin n → Frame.PartialCode, (∀ i, v i = (F.view a).up (s i)) ∧
      ∀ p c, Written p s c → Prefix F K e a p c

theorem answer_base {j : Nat} {v : Fin n → F.Value (.atom j)}
    (z : Neutral F K h A e (.atom j) v) : Answer F K h A e (.atom j) v := by
  have r : ∀ p c, shows F (.atom j) p v c → Built F K e (.atom j) p c := by
    intro p c m
    rcases z with ⟨_,t,u,g⟩ | ⟨s,y,f⟩
    · exact ⟨t,u,fun i => (g i).2.2 (p i) _ (m i)⟩
    have good (i : Fin n) : p i < F.limit ∧ s i (p i) = some (c i) ∧ c i ∈ F.pool := by
      apply (F.clipped _ _ _).mp
      have w := m i
      rw [y i] at w
      exact w
    obtain ⟨t,u,l,tl,g⟩ := f p c (fun i => (good i).2.1)
    refine ⟨t,u,?_⟩
    intro i
    rw [tl i]
    exact (F.clipped _ _ _).mpr ⟨(good i).1,g i,(good i).2.2⟩
  exact ⟨r,fun _ q c g => r q c (fun i => (g i).2)⟩

theorem extend_neutral {f : Fin n → F.Value (a ⇒ b)} {x : Fin n → F.Value a}
    (g : Neutral F K h A e (a ⇒ b) f) (r : Answer F K h A e a x)
    (s : Critical A a → Supported F K h e a x) :
    Neutral F K h A e b (fun i => f i (x i)) := by
  rcases g with ⟨u,w⟩ | ⟨l,y,w⟩
  · exact .inl ⟨fun p => u (.later p),supported_app w (s (u .first))⟩
  let t := fun (i : Fin n) z => (F.view a).down (x i) z
  refine .inr ⟨fun i z => Frame.combine a (l i z) (t i z),?_,?_⟩
  · intro i
    exact congrArg (fun u : F.Value (a ⇒ b) => u (x i)) (y i)
  intro p c m
  have pair (i : Fin n) : ∃ u z, l i (p i) = some u ∧ t i (p i) = some z ∧
      c i = .app a u z := by
    have z : Frame.combine a (l i (p i)) (t i (p i)) = some (c i) := m i
    cases j : l i (p i) with
    | none => rw [j] at z; contradiction
    | some u =>
      cases k : t i (p i) with
      | none => rw [j,k] at z; contradiction
      | some v =>
        rw [j,k] at z
        exact ⟨u,v,rfl,rfl,(Option.some.inj z).symm⟩
  let u := fun i => Classical.choose (pair i)
  let z := fun i => Classical.choose (Classical.choose_spec (pair i))
  have both (i : Fin n) : l i (p i) = some (u i) ∧ t i (p i) = some (z i) ∧
      c i = .app a (u i) (z i) := Classical.choose_spec (Classical.choose_spec (pair i))
  obtain ⟨j,hj,q,jq,uq⟩ := w p u (fun i => (both i).1)
  obtain ⟨b',hb,bz⟩ := r.1 p z (fun i => (both i).2.1)
  refine ⟨.app j b',And.intro hj hb,
    fun i k => Frame.combine a (q i k) ((F.view a).down (valuesAt F e b' i) k),?_,?_⟩
  · intro i
    change valuesAt F e j i (valuesAt F e b' i) = _
    rw [jq]
    rfl
  · intro i
    change Frame.combine a (q i (p i)) ((F.view a).down (valuesAt F e b' i) (p i)) = _
    rw [uq i,bz i,(both i).2.2]
    rfl

end Matching.CallSource
