import AdvGateList

/-! Table entries are shut if undefined. A defined entry checks both
successors, even if they coincide. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {P : Palette D} {q : Demand D n} {s t : Ports D n}
  {u : Wires D (n+2)} {a : Act} {j k : Name n}

abbrev Children (D : Type) := D × D → Wire

def entry (w : Children D) : Option (Bool → D × D) → Wire
  | none => off
  | some f => w (f true) ∘ w (f false)

def table (g : Game D) (a : Act) (x y : Port D) (w : Children D) : Wire :=
  feed x (fun i => feed y (fun j => entry w (g.next a i j)))

def allMix (P : Palette D) (x y : Port D) (w : Children D) : Wire :=
  diag x ∘ diag y ∘ sequence w P.pairs

variable {w : Children D} {o : Option (Bool → D × D)} {m : Mode D} {v : Env D n}
  {r : Row D n}

theorem entry_shape (p : ∀ i, Shape (w i)) (o) : Shape (entry w o) := by
  cases o with
  | none => exact .blank
  | some _ => exact (p _).comp (p _)

theorem entry_fix (p : ∀ i, Shape (w i)) (h : Fix (entry w o)) :
    ∃ f, o = some f ∧ ∀ b, Fix (w (f b)) := by
  cases o with
  | none => exact (fixed_never _ h).elim
  | some f =>
    obtain ⟨l,t⟩ := comp_fixes (p (f true)) (g := w (f false)) h
    exact ⟨f,rfl,fun b => by cases b; exact t; exact l⟩

theorem entry_live (p : ∀ i, Shape (w i)) (h : Live (entry w o)) : ∃ i, Live (w i) := by
  cases o with
  | none => exact (h.2 rfl).elim
  | some f => exact ⟨_,(comp_live (p (f true)) (g := w (f false)) h).1⟩

theorem table_shape (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) (g : Game D) (a) (r : Row D n) :
    Shape (table g a (s r) (t r) w) :=
  shape_feed b _ (fun _ => shape_feed c _ (fun _ => entry_shape p _))

theorem table_live (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) {g : Game D} (h : Live (table g a (s r) (t r) w)) :
    ∃ i, Live (w i) := by
  obtain ⟨_,_,l,_⟩ := trace_live b h
  obtain ⟨_,_,k,_⟩ := trace_live c l
  exact entry_live p k

theorem table_fix (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) (e : Selected s j) (d : Selected t k)
    {i : Bool} (h : Fix (table (B.game i) a (s (game i v)) (t (game i v)) w)) :
    ∃ f, (B.game i).next a (v j) (v k) = some f ∧ ∀ z, Fix (w (f z)) :=
  entry_fix p (reached c d (reached b e h))

theorem mixed_shape (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) (P : Palette D) (r : Row D n) :
    Shape (allMix P (s r) (t r) w) :=
  ((diag_gate b).shape _).comp (((diag_gate c).shape _).comp (sequence_shape p _))

theorem mixed_live (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) (h : Live (allMix P (s r) (t r) w)) : ∃ i, Live (w i) := by
  have l := (comp_live ((diag_gate b).shape r) h).2
  have z := (comp_live ((diag_gate c).shape r) l).2
  exact ⟨(B.ghost,B.ghost),sequence_live p z _ (P.covers _)⟩

theorem mixed_fix (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) (h : Fix (allMix P (s r) (t r) w)) :
    Fix (diag (s r)) ∧ Fix (diag (t r)) ∧ ∀ i, Fix (w i) := by
  obtain ⟨l,k⟩ := comp_fixes ((diag_gate b).shape r) h
  obtain ⟨j,z⟩ := comp_fixes ((diag_gate c).shape r) k
  exact ⟨l,j,fun i => sequence_fix p z i (P.covers _)⟩

end Matching.Adversary.Arena.Paths
