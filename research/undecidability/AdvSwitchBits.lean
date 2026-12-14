import AdvSwitchGrid
import AdvBranchPort

/-! A higher-order Boolean input. Three homogeneous tests, including
one doubled test, force projection on all independent Boolean inputs. -/
namespace Matching.Adversary.Switch

open Trim Hidden
open Powers (dark nil observe recognize numeral)

variable {J : Type} {Γ : Ctx} {n : Nat}

def pair : Tm Γ (A ⇒ A ⇒ B) :=
  .lam (.lam (.lam (.lam (.lam (.app
    (.app (.var (.vs (.vs (.vs (.vs .vz))))) (.var (.vs (.vs .vz))))
    (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs .vz))) (.var .vz)))))))

def make (l r : Tm Γ A) : Tm Γ B := .app (.app pair l) r

def flag (b : Bool) : Tm Γ B := if b then make E N else make N E

def extra : Tm Γ B := make D E

def vector : {n : Nat} → (Fin n → Tm [] B) → Sub (inputs n []) []
  | 0, _ => empty
  | n+1, f => push (f 0) (vector (n := n) (fun i => f i.succ))

def board (n : Nat) (s t : Run (Fin n)) : Sub (inputs n []) [] :=
  vector (fun i => make (action i s) (action i t))

theorem safe_vector (f : Fin n → Run J → Tm [] B)
    (p : ∀ j, Safe (fun s _ => eval dark nil (f j s))) :
    Supply (fun s => vector (fun i => f i s)) := by
  induction n with
  | zero => intro _ i; cases i
  | succ n ih =>
    intro _ i
    cases i with
    | vz => exact p 0
    | vs i => exact ih (fun j => f j.succ) (fun j => p j.succ) i

theorem rows (s : Run (Fin n)) : Supply (board n s) :=
  safe_vector (fun i t => make (action i s) (action i t))
    (fun i => ((closed pair).ap (closed _)).ap (action_safe i))

theorem cols (t : Run (Fin n)) : Supply (fun s => board n s t) :=
  safe_vector (fun i s => make (action i s) (action i t))
    (fun i => ((closed pair).ap (action_safe i)).ap (closed _))

def response (v : Tm (inputs n []) C) (q : Tm [] B) := sub (vector (fun _ => q)) v

def calibrated (v : Tm (inputs n []) C) :=
  Conv (response v (flag false)) one ∧
  Conv (response v (flag true)) two ∧
  Conv (response v extra) (numeral 4)

theorem free_sides (v : Tm (inputs n []) C) (p : calibrated v) :
    ∃ i : Fin n, ∀ s t, Conv (sub (board n (some s) (some t)) v) (scale (s i)) := by
  let read := fun s t => observe (sub (board n s t) v)
  have a : read lo hi = some 1 := recognize.mpr p.1
  have b : read hi lo = some 2 := recognize.mpr p.2.1
  have c : read boost hi = some 4 := recognize.mpr p.2.2
  obtain ⟨i,h⟩ := grid read (fun s => measured _ (rows s) v)
    (fun t => measured _ (cols t) v) a b c
  refine ⟨i,fun s t => ?_⟩
  have k := recognize.mp (h s t)
  cases e : s i <;> rw [e] at k <;> exact k

def assign (u : Fin n → Bool) := @vector n (fun i => flag (u i))

theorem honest (v : Tm (inputs n []) C) (p : calibrated v) :
    ∃ i : Fin n, ∀ u, Conv (sub (assign u) v) (scale (u i)) := by
  obtain ⟨i,h⟩ := free_sides v p
  refine ⟨i,fun u => ?_⟩
  have eq : (fun j => flag (Γ := []) (u j)) =
      (fun j => make (action j (some u)) (action j (some (fun k => !u k)))) := by
    funext j
    cases e : u j <;> simp [flag,action,e]
  unfold assign
  rw [eq]
  exact h _ _

def readBit : Tm (inputs 1 []) C := .app (.app (.var .vz) two) one

theorem compute (l r : Tm Γ A) (s t : Tm Γ C) :
    Conv (.app (.app (make l r) s) t) (Powers.join (.app l s) (.app r t)) := by
  apply by_eval
  intro e
  rfl

theorem pass (l r : Tm [] A) (z : Tm [] C) (p : Conv (.app l two) z)
    (q : Conv (.app r one) one) : Conv (.app (.app (make l r) two) one) z := by
  apply (compute _ _ _ _).trans
  apply (Conv.app (Conv.app (Conv.refl _) p) q).trans
  apply by_eval
  intro e
  rfl

theorem possible : calibrated readBit := by
  have p : Conv (Γ := []) (.app E one) one := conv_iff.mpr rfl
  have q : Conv (Γ := []) (.app N one) one := conv_iff.mpr rfl
  exact ⟨pass N E one (conv_iff.mpr rfl) p,pass E N two (conv_iff.mpr rfl) q,
    pass D E (numeral 4) (witness none) p⟩

end Matching.Adversary.Switch
