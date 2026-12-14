import AdvOriginMap

/-! Both sides have access to marks 1 through n. Only the right
    side may also observe mark 0. The same term can be used after
    fresh marks have been added at the front of the context. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}
variable {b₀ : Bool}

def top (D : Ty) (b : Bool) : Ctx := if b then [Key D] else []

def scope (D : Ty) (b : Bool) : Nat → Ctx
  | 0 => top D b
  | n+1 => Key D :: scope D b n

def atTop (p : Model D → Bool) : (b : Bool) → Assignment Counts (top D b)
  | false => nil
  | true => extend (a := Key D) (mark p (some 0)) nil

def supply (p : Model D → Bool) (b : Bool) :
    (n : Nat) → Assignment Counts (scope D b n)
  | 0 => atTop p b
  | n+1 => extend (a := Key D) (mark p (some (n+1))) (supply p b n)

def Has (p : Model D → Bool) (b : Bool) (n : Nat) (a : Ty) (x : Model a) :=
  ∃ t : Tm (scope D b n) a, eval dark (supply p b n) t = x

def Covers (p : Model D → Bool) (b : Bool) (n : Nat) (e : Assignment Counts Γ) :=
  ∀ {a} (i : Var Γ a), Has p b n a (e i)

theorem has_term (t : Tm Γ a) (e : Assignment Counts Γ) (h : Covers p b₀ n e) :
    Has p b₀ n a (eval dark e t) := by
  let σ : Sub Γ (scope D b₀ n) := fun i => Classical.choose (h i)
  refine ⟨sub σ t,?_⟩
  rw [eval_sub]
  congr 1
  funext _ i
  exact Classical.choose_spec (h i)

theorem has_closed (t : Tm [] a) : Has p b₀ n a (eval dark nil t) :=
  has_term t nil (fun i => nomatch i)

theorem Has.app {f : Model (a ⇒ b)} {x : Model a} (h : Has p b₀ n (a ⇒ b) f)
    (k : Has p b₀ n a x) : Has p b₀ n b (f x) := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨u,rfl⟩ := k
  exact ⟨.app t u,rfl⟩

theorem Has.lift {x : Model a} (h : Has p b₀ n a x) (k : n ≤ m) :
    Has p b₀ m a x := by
  induction k with
  | refl => exact h
  | @step m _ ih =>
    obtain ⟨t,rfl⟩ := ih
    exact ⟨ren (shift (a := Key D)) t,eval_ren dark t (shift (a := Key D)) (supply p b₀ (m+1))⟩

theorem has_fresh : Has p b₀ (n+1) (Key D) (mark p (some (n+1))) := ⟨.var .vz,rfl⟩

theorem has_special : Has p true 0 (Key D) (mark p (some 0)) := ⟨.var .vz,rfl⟩

theorem has_black : Has p b₀ n a (black a) := ⟨.con 0,rfl⟩

theorem has_empty {x : Model a} (h : Has p false 0 a x) :
    ∃ t : Tm [] a, eval dark nil t = x := h

variable {φ : Tag → Tag}

theorem map_supply (u : Arena.Pure D) (h : φ none = none)
    (r : ∀ k ≤ n, φ (some k) = some k) (i : Var (scope D b₀ n) a) :
    Map φ a (supply p b₀ n i) (supply p b₀ n i) := by
  induction n generalizing a with
  | zero =>
    cases b₀ with
    | false => exact nomatch i
    | true =>
      change Var [Key D] a at i
      cases i with
      | vz =>
        have z := mark_map u h p (some 0)
        rw [r _ (Nat.le_refl _)] at z
        exact z
      | vs i => exact nomatch i
  | succ n ih =>
    change Var (Key D :: scope D b₀ n) a at i
    cases i with
    | vz =>
      have z := mark_map u h p (some (n+1))
      rw [r _ (Nat.le_refl _)] at z
      exact z
    | vs i => exact ih (fun k v => r k (Nat.le_succ_of_le v)) i

theorem Has.map {x : Model a} (k : Has p b₀ n a x) (u : Arena.Pure D)
    (h : φ none = none) (r : ∀ j ≤ n, φ (some j) = some j) : Map φ a x x := by
  obtain ⟨t,rfl⟩ := k
  exact map_term h t _ _ (fun i => map_supply u h r i)

end Matching.Adversary.Origin
