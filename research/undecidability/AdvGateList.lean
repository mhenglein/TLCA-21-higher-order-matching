import AdvGateStop

/-! MIX inspects a composition of every child. GROUP inspects a product.
The comparison for SAME uses the single homogeneous child. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {P : Palette D} {q : Demand D n} {s t : Ports D n}
  {u : Wires D (n+2)} {a : Act} {j k : Name n}

def sequence (v : I → Wire) : List I → Wire
  | [] => id
  | i :: l => v i ∘ sequence v l

def product (v : I → Wire) : List I → Wire
  | [] => off
  | i :: l => times (v i) (product v l)

def verify (v : Wire) (x y : Level) : Wire := times (check (x.mul y)) v

variable {v : I → Wire} {l : List I}

theorem sequence_shape (p : ∀ i, Shape (v i)) (l) : Shape (sequence v l) := by
  induction l with
  | nil => exact .direct
  | cons i _ h => exact (p i).comp h

theorem product_shape (p : ∀ i, Shape (v i)) (l) : Shape (product v l) := by
  induction l with
  | nil => exact .blank
  | cons i _ h => exact (p i).times h

theorem sequence_fix (p : ∀ i, Shape (v i)) (h : Fix (sequence v l)) :
    ∀ i ∈ l, Fix (v i) := by
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons i l ih =>
    obtain ⟨a,b⟩ := comp_fixes (p i) (g := sequence v l) h
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

theorem sequence_live (p : ∀ i, Shape (v i)) (h : Live (sequence v l)) :
    ∀ i ∈ l, Live (v i) := by
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons i l ih =>
    obtain ⟨a,b⟩ := comp_live (p i) (g := sequence v l) h
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

theorem product_cold (h : product v l one = one) : ∀ i ∈ l, v i one = one := by
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons i l ih =>
    obtain ⟨a,b⟩ := (mul_cold _ _).mp h
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

theorem verify_shape {w} (p : Shape w) (x y) : Shape (verify w x y) :=
  (check_shape _).times p

theorem verify_open (w x y) : Open (verify w x y) :=
  fun h => check_open _ ((mul_cold _ _).mp h).1

theorem verified {w x y} (h : verify w x y one = one) :
    (x = one ∧ y = one) ∧ w one = one := by
  obtain ⟨a,b⟩ := (mul_cold _ _).mp h
  exact ⟨(mul_cold _ _).mp (checked a),b⟩

theorem sequence_id (p : ∀ i, v i = id) (l) : sequence v l = id := by
  induction l with
  | nil => rfl
  | cons i l h => rw [sequence,p i,h]; rfl

theorem product_unit (p : ∀ i, v i one = one) (l) : product v l one = one := by
  induction l with
  | nil => rfl
  | cons i l h => exact (mul_cold _ _).mpr ⟨p _,h⟩

end Matching.Adversary.Arena.Paths
