import TraceCutProbe

/-! Only ordered sublists of the finite positive tests need
bounded representatives. Their substitutions are arbitrary open
terms. Their result codes belong to the target pool. -/
namespace Matching.TraceCut

open Positive (PositiveSuite Preserves)
open Ground (higher)

variable {Γ : Ctx} {P : Problem} {F : Frame} {a : Ty} {n : Nat}

def minimum (a : Ty) := limit (params a []) a.result

def Sample (F : Frame) (a : Ty)
    (t : Tm (params a []) (.atom a.result)) (ps : List (Trial (params a []))) :=
  ps.length ≤ (Positive.keys F a).rows.length ∧
    ∀ p ∈ ps, p.ctx.length < F.limit ∧ nf (sub p.give t) ∈ F.pool

def Bound (F : Frame) (a : Ty) (n : Nat) :=
  ∀ t : Tm (params a []) (.atom a.result), Long t →
    ∀ ps, Sample F a t ps → Ordered a.result ps →
      ∃ u, Fits n u ∧ ∀ p ∈ ps, Conv (sub p.give u) (sub p.give t)

theorem enough (l : minimum a ≤ n) : (higher (params a [])).length ≤ n := by
  unfold minimum limit allowance Pair at l
  rw [Ground.higher_cons,Ground.higher_cons] at l
  omega

theorem sampled {t : Tm (params a []) (.atom a.result)} {ps : List (Positive.Probe a)}
    (d : PositiveSuite F (wrap [] a t) ps) {qs} (h : qs.Sublist (ps.map trial)) :
    Sample F a t qs := by
  refine ⟨Nat.le_trans h.length_le (by rw [List.length_map]; exact d.1),?_⟩
  intro p m
  obtain ⟨r,u,rfl⟩ := List.mem_map.mp (h.subset m)
  have e := d.2 r u
  exact ⟨e.1,(tested r t).same_nf ▸ e.2⟩

theorem one (l : minimum a ≤ n) (h : Bound F a n) (v : Tm [] a) (g : Long v) :
    ∃ u : Tm [] a, Fits n u ∧ Preserves F a [] (F.denote v) (F.denote u) := by
  obtain ⟨t,y,rfl⟩ := opened v g
  obtain ⟨ps,d,z⟩ := Positive.finite_tests F (wrap [] a t)
  obtain ⟨u,w,k⟩ := (realize (ps := ps.map trial) l t).mpr
    (fun qs m => h t y qs (sampled d m))
  refine ⟨_,wrapped a [] u (enough l) w,z _ ?_⟩
  intro p m
  exact (tested p t).trans ((k _ (List.mem_map_of_mem m)).symm.trans (tested p u).symm)

end Matching.TraceCut
