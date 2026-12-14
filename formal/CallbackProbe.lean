import CallbackSubstitute

namespace Matching.Callback

variable {i d k n b : Nat} {f : Unary} {m : Query}

def body (k : Nat) (f : Unary) := (run f (dot k)).1

def trace (k : Nat) (m : Query) := (ask m (fresh k)).1

def context (m : Query) : Unary :=
  ⟨fun x => m.1 (fun _ => x),fun s x => m.2 s (fun _ => x)⟩

theorem context_run (m : Query) (x : Cell) : run (context m) x = ask m (reset x) := rfl

theorem context_real (h : Real (K i) d m) : Real (D i) d (context m) := by
  constructor
  · intro w p u v z
    have y : Lift w (D i) (reset u) (reset v) := fun _ _ _ => z
    exact h.natural _ p _ _ y
  · intro n le x u
    exact (h.more le).apply (real_reset u)

theorem body_real (h : Real (D i) d f) (p : d ≤ k) : Honest (k+1) (run f (dot k)) :=
  ((h.more (Nat.le_succ_of_le p)).apply (real_dot _ (Nat.lt_succ_self k))).cell

theorem trace_real (h : Real (K i) d m) (p : d ≤ k) : Honest (k+1) (ask m (fresh k)) :=
  ((h.more (Nat.le_succ_of_le p)).apply (real_fresh _ (Nat.lt_succ_self k))).cell

theorem body_at (h : Real (D i) d f) (p : d ≤ k) (x : Shape) :
    f.1 x = Shape.plug k x (body k f) :=
  (unary_link h p ⟨x,fun _ _ => .con 0⟩).1.symm

theorem run_at (h : Real (D i) d f) (p : d ≤ k) (x : Cell) :
    (run f x).1 = Shape.plug k x.1 (body k f) := body_at h p x.1

theorem ask_at (h : Real (K i) d m) (p : d ≤ k) (f : Unary) :
    (ask m f).1 = Shape.run k f.1 (trace k m) := (query_link h p f).1.symm

theorem ask_body (h : Real (K i) d m) (p : d ≤ k)
    (u : Real (D i) n f) (q : n ≤ b) :
    (ask m f).1 = Shape.act k b (body b f) (trace k m) := by
  rw [ask_at h p]
  exact congrArg (fun g => Shape.run k g (trace k m)) (funext (body_at u q))

theorem proper_score (h : Real (K i) d m) (p : d ≤ k)
    (u : Real (D i) n f) (q : n ≤ b) (r : Shape.Proper b (body b f)) :
    (trace k m).score ≤ (ask m f).1.score := by
  rw [ask_body h p u q]
  exact Shape.act_score r _

theorem proper_strict (h : Real (K i) d m) (p : d ≤ k)
    (u : Real (D i) n f) (q : n ≤ b) (r : Shape.Proper b (body b f))
    (seen : k ∈ (trace k m).labels) (off : (body b f).lit = false)
    (old : (body b f).labels ⊆ (trace k m).labels) (fresh : k ∉ (body b f).labels) :
    (trace k m).score < (ask m f).1.score := by
  rw [ask_body h p u q]
  exact Shape.act_strict r seen off old fresh

end Matching.Callback
