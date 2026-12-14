import GroupTerms

/-! Every bounded derivation preserves goodness on any one pullback
of rows that fits in the budget. At a lambda it suffices to use the
premise indexed by the template being tested. -/
namespace Matching.Group

open Rows

variable {P : Arena} {a b : Ty} {k m : Nat} {Γ : Ctx}
  {r : Fin m → Obs P} {e : Fin m → Env P Γ}

def Has (r : Fin m → Obs P) (e : Fin m → Env P Γ) (x : Fin m → P.F.Value a) :=
  ∃ u : Fin m → D P a, Good r (bits r e) a u ∧ ∀ i, (u i).val = x i

theorem Has.inside {x : Fin m → P.F.Value a} (p : Has r e x) (i : Fin m) :
    Inside P.F P.K P.h a (x i) := by
  obtain ⟨v,_,g⟩ := p
  rw [← g]
  exact (v i).property

theorem Has.exact {x : Fin m → D P a} (p : Has r e (fun i => (x i).val)) :
    Good r (bits r e) a x := by
  obtain ⟨v,t,g⟩ := p
  have : v = x := funext (fun i => Subtype.ext (g i))
  exact this ▸ t

theorem Has.app {f : Fin m → P.F.Value (a ⇒ b)} {v : Fin m → P.F.Value a}
    (p : Has r e f) (q : Has r e v) : Has r e (a := b) (fun i => f i (v i)) := by
  obtain ⟨u,s,g⟩ := p
  obtain ⟨x,t,h⟩ := q
  exact ⟨_,applied P a s t,fun i => by change _ = f i (v i); erw [← g i,← h i]; rfl⟩

theorem cover {w : World P.F.Base k} {v : Fin w.n → P.F.Value a} {q : Bool}
    (le : P.d ≤ k) (fit : m ≤ k) (p : Der P.K P.F.interp k w a v q)
    (z : Fin m → Fin w.n) (g : ∀ {b} {x : Fin w.n → P.F.Value b}, w.given b x →
      Has r e (fun i => x (z i))) : Has r e (fun i => v (z i)) := by
  induction p with
  | var y => exact g y
  | @con _ b i y => exact ⟨_,term_good (P := P) (e := e) (t := .con (a := b) i) y,fun _ => rfl⟩
  | app _ _ ihf ihx => exact (ihf z g).app (ihx z g)
  | base _ ih => exact ih z g
  | @lam w a b f l ih =>
    let v : Fin m → D P (a ⇒ b) := fun i =>
      ⟨f (z i),inside_at le (Der.lam l) (z i) (fun y => (g y).inside i)⟩
    refine ⟨v,?_,fun _ => rfl⟩
    intro t h
    apply Has.exact
    refine ih fit z (fun i => (t i).val) id ?_
    intro b x y
    cases y with
    | old u => exact g u
    | fresh => exact ⟨_,(template_rep h).good,fun _ => rfl⟩

theorem recover (le : P.d ≤ k) (fit : m ≤ k)
    (z : CallSource.Env P.F m Γ) (w : CallSource.Model P.F P.K P.h z)
    {q : Bool} {v : Fin m → P.F.Value (O P)}
    (p : Der P.K P.F.interp k (CallSource.grid P.F fit z) (O P) v q)
    (r : Fin m → Obs P) :
    ∃ t : Tm Γ (O P), Uses P.K t ∧ ∀ i, P.F.read (v i) (r i).slot = some (r i).code ↔
      P.F.read (eval P.F.interp (z i) t) (r i).slot = some (r i).code := by
  let e : Fin m → Env P Γ := fun i {_} j => ⟨z i j,w i j⟩
  have h : Has r e v := by
    apply cover (r := r) (e := e) le fit p id
    rintro a x ⟨j,rfl⟩
    exact ⟨_,term_good (t := .var j) trivial,fun _ => rfl⟩
  obtain ⟨u,g,a⟩ := h
  obtain ⟨t,b,y⟩ := g rfl
  exact ⟨t,b,fun i => by rw [← a i]; exact y i⟩

end Matching.Group
