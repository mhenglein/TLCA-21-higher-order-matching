import RelaySeparate

/-! Strict growth yields two copies of one head. The comparison
does not require a bound on the number or depth of visits to W. -/
namespace Matching.Relay

open Profile (Callback)

variable {i k : Nat} {w : Image (Callback i k)}

theorem inputs (h : Real (Callback i k) w) (p : Paint) (b : Nat → Plan)
    (l : Path) (d j : Nat) :
    let g := kids (copies w p) b l d clearEnv
    Sends (Sent g l (once i k (w p))) (Output g) (g j) := by
  let g := kids (copies w p) b l d clearEnv
  have r := child_real h p (b j) (child l j) d
  cases e : (unary (g j) hole).1 with
  | some c => exact reset (p := id) r e ⟨j,rfl⟩
  | none =>
    refine send (p := id) r e ?_
    intro x c u
    exact (local_head h p b l d j x c u).imp_right (fun a => ⟨j,e,a⟩)

theorem growth (h : Real (Callback i k) w) (p : Paint) (t : Plan) (l : Path) (d : Nat) :
    Improves (once i k (w p)) (visit (copies w p) t l d clearEnv) := by
  induction t generalizing l d with
  | dead | param => intro _ h; cases h
  | call b ih =>
    rw [at_call]
    have e := separate h p b l d (fun j => ih j _ _)
    have v := compare_feeds (g := kids (copies w p) b l d clearEnv) h
      (mark l ∘ p) (inputs h p b l d)
    exact combine_step e v.1 v.2

def runOne (i k : Nat) (w : Point (Callback i k)) (t : Plan) :=
  visit (fun _ => w) t [] 0 clearEnv

theorem shrinks (h : Real (Callback i k) w) (p : Paint) (t : Plan)
    {c : Print} (e : (runOne i k (w p) t).1 = some c) :
    ∃ v, (once i k (w p)).1 = some v ∧ v.size ≤ c.size ∧
      (v.size = c.size → once i k (w p) = runOne i k (w p) t) := by
  have f : wash (visit (copies w p) t [] 0 clearEnv) = runOne i k (w p) t :=
    erases h p t _ _
  obtain ⟨u,a,rfl⟩ := Option.map_eq_some_iff.mp ((congrArg Prod.fst f).trans e :
    (visit (copies w p) t [] 0 clearEnv).1.map Print.wash = some c)
  obtain ⟨v,b,g⟩ := growth h p t [] 0 _ a
  rw [Print.size_wash]
  refine ⟨v,b,?_,?_⟩
  · exact (improved_size (growth h p t [] 0) a).elim (fun x m =>
      (Option.some.inj (m.1.symm.trans b)) ▸ m.2)
  · intro eq
    rw [← f]
    exact (g.resolve_right (fun r => Nat.ne_of_lt r.1 eq)).symm

end Matching.Relay
