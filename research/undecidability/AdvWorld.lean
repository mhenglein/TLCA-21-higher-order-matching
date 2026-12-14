import AdvCounter

/-! A tape of independent ground inputs allows one fresh coordinate
when testing a unary function. World maps are reindexings of the tape. -/
namespace Matching.Adversary.Powers

open Trim

abbrev Tape := Nat → Option Nat
abbrev Family (J : Type) (a : Ty) := Point J → Tape → Model a

variable {J : Type} {Γ : Ctx} {a : Ty}

def offset (n : Nat) : Option Nat → Option Nat := Option.map (fun k => n + k)

theorem offset_zero (v) : offset 0 v = v := by cases v <;> simp [offset]

theorem offset_add (m n : Nat) (v) :
    offset m (offset n v) = offset (m + n) v := by
  cases v <;> simp [offset,Nat.add_assoc]

theorem offset_power (m n : Nat) (v) :
    power (offset n) m v = offset (m * n) v := by
  induction m with
  | zero => rw [power,Nat.zero_mul,offset_zero]
  | succ m ih => rw [power,ih,offset_add,Nat.succ_mul,Nat.add_comm n]

def Ground (v : Point J → Tape → Option Nat) :=
  (∀ x e, v x e = none) ∨
    ∃ j p, ∀ x e, v x e = offset (weight p x) (e j)

def Good : (a : Ty) → Family J a → Prop
  | .atom _, v => Ground v
  | .arr a b, f => ∀ (ρ : Nat → Nat) (v : Family J a), Good a v →
      Good b (fun x e => f x (e ∘ ρ) (v x e))

theorem Good.rename {u : Family J a} (h : Good a u) (ρ : Nat → Nat) :
    Good a (fun x e => u x (e ∘ ρ)) := by
  cases a with
  | atom =>
    rcases h with k | ⟨j,p,k⟩
    · exact Or.inl (fun x e => k x _)
    · exact Or.inr ⟨ρ j,p,fun x e => k x _⟩
  | arr => exact fun τ v p => h (τ ∘ ρ) v p

theorem black_good (a : Ty) : Good (J := J) a (fun _ _ => black a) := by
  induction a with
  | atom => exact Or.inl fun _ _ => rfl
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem good_term (t : Tm Γ a) (v : Point J → Tape → Assignment Counts Γ)
    (h : ∀ {b} (j : Var Γ b), Good b (fun x e => v x e j)) :
    Good a (fun x e => eval dark (v x e) t) := by
  induction t with
  | var j => exact h j
  | con => exact black_good _
  | app _ _ f g => exact f v h id _ (g v h)
  | lam _ ih =>
    intro ρ u p
    apply ih (fun x e => extend (u x e) (v x (e ∘ ρ)))
    intro _ i
    cases i with
    | vz => exact p
    | vs i => exact (h i).rename ρ

theorem coordinate (j : Nat) : Good (J := J) o (fun _ e => e j) :=
  Or.inr ⟨j,.zero,fun _ _ => (offset_zero _).symm⟩

theorem Ground.move {v : Point J → Tape → Option Nat} (h : Ground v) (p : Poly J) :
    Ground (fun x e => offset (weight p x) (v x e)) := by
  rcases h with k | ⟨j,q,k⟩
  · exact Or.inl (fun x e => by dsimp only; rw [k]; rfl)
  · exact Or.inr ⟨j,.plus p q,fun x e => by dsimp only; rw [k,offset_add,weight]⟩

theorem next_good : Good (J := J) U (fun _ _ => up) := by
  intro _ v h
  have k : up = offset (weight (.one : Poly J) ones) := by
    funext t
    cases t <;> simp [offset,weight,up,Nat.add_comm]
  rw [k]
  exact Ground.move h .one

def front (u : Option Nat) (e : Tape) : Tape
  | 0 => u
  | j+1 => e j

/-- A unary function either ignores its argument or adds the same
polynomial number of applications to it on every positive input. -/
theorem unary {v : Family J U} (h : Good U v) :
    (∃ w, Ground (J := J) w ∧ ∀ x e y, v x e y = w x e) ∨
      ∃ p, ∀ x e y, v x e y = offset (weight p x) y := by
  have k : Ground (fun x e => v x (e ∘ Nat.succ) (e 0)) := h Nat.succ _ (coordinate 0)
  rcases k with d | ⟨j,p,d⟩
  · exact Or.inl ⟨fun _ _ => none,Or.inl (fun _ _ => rfl),fun x e y => d x (front y e)⟩
  · cases j with
    | zero => exact Or.inr ⟨p,fun x e y => d x (front y e)⟩
    | succ j =>
      exact Or.inl ⟨_,Or.inr ⟨j,p,fun _ _ => rfl⟩,fun x e y => d x (front y e)⟩

theorem numeral_good (j : J) :
    Good C (fun x _ => count (x j + 1)) := by
  intro _ u h ρ v k
  have h' := h.rename ρ
  rcases unary h' with ⟨w,d,e⟩|⟨p,e⟩
  · have s : (fun x t => count (x j + 1) (u x (t ∘ ρ)) (v x t)) = w := by
      funext x t
      exact e x t _
    rw [s]
    exact d
  · have s : (fun x t => count (x j + 1) (u x (t ∘ ρ)) (v x t)) =
        (fun x t => offset (weight (.times j p) x) (v x t)) := by
      funext x t
      have l : u x (t ∘ ρ) = offset (weight p x) := funext (e x t)
      rw [l]
      exact offset_power _ _ _
    rw [s]
    exact Ground.move k _

end Matching.Adversary.Powers
