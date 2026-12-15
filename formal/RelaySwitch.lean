import RelaySplit

/-! The switch lemma. If the full outputs agree, the default's
support works by the size comparison on every mask. Otherwise,
two visible copies free up one unit to pay for the switch itself. -/
namespace Matching.Relay

open Profile (Mask Keeps full Callback)

def choose (d : Nat) (u v : Mask → Cell) (m : Mask) :=
  if m d then u m else v m

variable {u v s : Mask → Cell}

theorem switch (d : Nat) (a : GoodAt u) (b : GoodAt v) (p : ∀ m, Smaller (v m) (u m))
    (q : GoodAt s) (h : ∀ m, wash (s m) = u m) (g : Improves (v full) (s full)) :
    GoodAt (choose d u v) := by
  constructor
  · intro m
    change Smaller (if m d then u m else v m) (u full)
    split
    · exact a.1 m
    · exact (p m).trans (a.1 m)
  · intro c e
    change (u full).1 = some c at e
    by_cases z : u full = v full
    · obtain ⟨L,B,w,l,r⟩ := b.2 c (z ▸ e)
      refine ⟨L,B,w,l,?_⟩
      intro m t
      have y := (r m t).trans z.symm
      change (if m d then u m else v m) = u full
      split
      · exact sandwich (a.1 m) (y ▸ p m) e
      · exact y
    · have eq : (s full).1.map Print.wash = some c := (congrArg Prod.fst (h full)).trans e
      obtain ⟨f,w,rfl⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨_,_,step⟩ := g f w
      have split := (step.resolve_left (fun k => z ((h full).symm.trans k))).2
      obtain ⟨L,B,t,k,y⟩ := q.2 _ w
      obtain ⟨M,v',l⟩ := fewer split t
      refine ⟨d :: L,M,v',by rw [List.length_cons,Print.size_wash]; omega,?_⟩
      intro m j
      have r := y m (fun _ h => j _ (List.mem_cons_of_mem _ h))
      change (if m d then u m else v m) = u full
      rw [ite_eq_left (j d List.mem_cons_self),← h m,r,h]

variable {i k : Nat} {w : Family (Callback i k)}

theorem run_good (h : Safe (Callback i k) w) (p : Paint) (t : Plan) :
    GoodAt (fun m => runOne i k (w m p) t) :=
  (safe_visit t (fun _ => w) [] 0 (fun _ _ _ => hole)
    (fun _ => h) (fun _ => Safe.blank _)).2 p

theorem switch_good (d : Nat) (h : Safe (Callback i k) w) (p : Paint) (t : Plan) :
    GoodAt (choose d (fun m => runOne i k (w m p) t) (fun m => once i k (w m p))) :=
  switch d (run_good h p t) ((safe_once h).2 p)
    (fun m _ => shrinks (h.1 m) p t) (copies_good h p t)
    (fun m => erases (h.1 m) p t [] 0) (growth (h.1 full) p t [] 0)

end Matching.Relay
