import StretchVectorSafe

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open CompleteHead (altered exception)

/-- Read a term three ways. The unaltered family is safe. At
ground, equality between the probe function and P is sufficient
for a safe change. At an arrow we pass related triples. -/
def Compare (P : Test r) (n : Nat) : (a : Ty) → Family a → (Tuple r → Obj a) → Obj a → Prop
  | .atom i, x, p, u =>
      Safe (O i) x ∧ (p = P → Safe (O i) (altered x n u))
  | a ⇒ b, f, p, v => Safe (a ⇒ b) f ∧
      ∀ x q u, Compare P n a x q u →
        Compare P n b (fun k => f k (x k)) (fun z => p z (q z)) (v u)

variable {Γ : Ctx} {a b : Ty} {i r m n : Nat} {P : Test r}
  {x : Family a} {p : Tuple r → Obj a} {u : Obj a}

theorem Compare.safe (h : Compare P n a x p u) : Safe a x := by cases a <;> exact h.1

theorem compare_bare (q : Bare a x) (p : Tuple r → Obj a) (u : Obj a) :
    Compare P n a x p u := by
  induction a with
  | atom => exact ⟨(safe_reads_bare _).2 _ q,fun _ => exception q _ _⟩
  | arr a b _ ih =>
    exact ⟨(safe_reads_bare _).2 _ q,fun _ _ _ h =>
      ih (bare_app q ((safe_reads_bare _).1 _ h.safe)) _ _⟩

theorem compare_term (t : Tm Γ a) (e : Envs Γ) (d : Tuple r → Assignment Tree Γ)
    (s : Assignment Tree Γ) (h : ∀ {b} (j : Var Γ b),
      Compare P n b (fun k => e k j) (fun z => d z j) (s j)) :
    Compare P n a (Interpreted t e) (fun z => eval rigid (d z) t) (eval rigid s t) := by
  induction t with
  | var j => exact h j
  | con j => exact compare_bare (bare_const _ j) _ _
  | app f t ih iu => exact (ih e d s h).2 _ _ _ (iu e d s h)
  | lam t ih =>
    refine ⟨safe_term _ _ (fun j => (h j).safe),?_⟩
    intro x q u v
    apply ih (fun k => extend (x k) (e k)) (fun z => extend (q z) (d z)) (extend u s)
    intro _ j
    cases j with
    | vz => exact v
    | vs j => exact h j

theorem compare_vector {f : Family (Iter a b m)} {p : Tuple r → Obj (Iter a b m)}
    {u : Obj (Iter a b m)} (h : Compare P n (Iter a b m) f p u)
    (x : Mode → Vec m (Obj a)) (q : Tuple r → Vec m (Obj a)) (v : Vec m (Obj a))
    (l : ∀ j, Compare P n a (fun k => x k j) (fun z => q z j) (v j)) :
    Compare P n b (fun k => pour (a := a) (b := b) (f k) (x k))
      (fun z => pour (a := a) (b := b) (p z) (q z)) (pour (a := a) (b := b) u v) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    exact ih (h.2 _ _ _ (l 0)) (fun k j => x k j.succ) (fun z j => q z j.succ)
      (fun j => v j.succ) (fun _ => l _)

end Matching.StretchOps
