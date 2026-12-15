import Semantics

/-! Application count, distinct formal unary operators, and ground
indeterminates. A bit on an ordinary application identifies a context
that has supplied at least one of its own applications. -/
namespace Matching.Callback

inductive Shape where
  | name
  | hole (i : Nat)
  | lam (t : Shape)
  | app (lit : Bool) (f u : Shape)
  | mark (i : Nat) (t : Shape)
  deriving DecidableEq, Repr

namespace Shape

def size : Shape → Nat
  | .name | .hole _ => 0
  | .lam t => t.size
  | .app _ f u => f.size + u.size + 1
  | .mark _ u => u.size + 1

def labels : Shape → List Nat
  | .name | .hole _ => []
  | .lam u => u.labels
  | .app _ f u => f.labels ++ u.labels
  | .mark i u => i :: u.labels

def holes : Shape → List Nat
  | .name => []
  | .hole i => [i]
  | .lam u | .mark _ u => u.holes
  | .app _ f u => f.holes ++ u.holes

def lit : Shape → Bool
  | .name | .hole _ => false
  | .lam u | .mark _ u => u.lit
  | .app b f u => b || f.lit || u.lit

def Closed (k : Nat) (t : Shape) := (∀ i ∈ t.holes, i < k) ∧ (∀ i ∈ t.labels, i < k)

variable {n k : Nat} {t f u : Shape} {b : Bool}

theorem closed_app : Closed k (.app b f u) ↔ Closed k f ∧ Closed k u := by
  simp only [Closed,holes,labels,List.mem_append]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨⟨fun i m => h i (.inl m),fun i m => g i (.inl m)⟩,
      fun i m => h i (.inr m),fun i m => g i (.inr m)⟩
  · rintro ⟨⟨h,g⟩,p,q⟩
    exact ⟨fun i m => m.elim (h i) (p i),fun i m => m.elim (g i) (q i)⟩

theorem closed_mark : Closed k (.mark n t) ↔ n < k ∧ Closed k t := by
  simp [Closed,holes,labels,and_left_comm]

theorem Closed.mono (h : Closed k t) (p : k ≤ n) : Closed n t :=
  ⟨fun i m => Nat.lt_of_lt_of_le (h.1 i m) p,fun i m => Nat.lt_of_lt_of_le (h.2 i m) p⟩

theorem count (t : Shape) : t.labels.length + t.lit.toNat ≤ t.size := by
  induction t with
  | name | hole => exact Nat.le_refl _
  | lam _ ih => exact ih
  | mark _ _ ih => simp only [labels,List.length_cons,lit,size]; omega
  | app b f u ih iu =>
    simp only [labels,List.length_append,lit,size]
    cases b <;> cases f.lit <;> cases u.lit <;> simp only [Bool.or_false,Bool.or_true,
      Bool.toNat_true,Bool.toNat_false] <;> omega

def plug (k : Nat) (x : Shape) : Shape → Shape
  | .name => .name
  | .hole i => if i = k then x else .hole i
  | .lam t => .lam (plug k x t)
  | .app b f u => .app b (plug k x f) (plug k x u)
  | .mark i t => .mark i (plug k x t)

def run (k : Nat) (v : Shape → Shape) : Shape → Shape
  | .name => .name
  | .hole i => .hole i
  | .lam t => .lam (run k v t)
  | .app b f u => .app b (run k v f) (run k v u)
  | .mark i t => if i = k then v (run k v t) else .mark i (run k v t)

theorem plug_absent {x : Shape} (p : k ∉ t.holes) : plug k x t = t := by
  induction t with
  | name => rfl
  | hole i => simp only [holes,List.mem_singleton] at p; rw [plug,ite_eq_right (Ne.symm p)]
  | lam _ ih => rw [plug,ih p]
  | mark _ _ ih => rw [plug,ih p]
  | app _ _ _ ih iu =>
    simp only [holes,List.mem_append,not_or] at p
    rw [plug,ih p.1,iu p.2]

theorem run_absent {v : Shape → Shape} (p : k ∉ t.labels) : run k v t = t := by
  induction t with
  | name | hole => rfl
  | lam _ ih => rw [run,ih p]
  | app _ _ _ ih iu =>
    simp only [labels,List.mem_append,not_or] at p
    rw [run,ih p.1,iu p.2]
  | mark i t ih =>
    simp only [labels,List.mem_cons,not_or] at p
    rw [run,ite_eq_right (Ne.symm p.1),ih p.2]

end Shape
end Matching.Callback
