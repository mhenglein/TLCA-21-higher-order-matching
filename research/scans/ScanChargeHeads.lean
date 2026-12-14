import ScanCharge

namespace Matching.Scan.Track

open HOM.Extraction (Sem SEnv Body stateS allocS readerS fieldS pinS slotIndices outerSummary evalS)
open Live (width refs narrow)
variable {L : Type} {Γ : Ctx} {a : Ty} {b : GT} {k n i : Nat} {T : List (Option Nat)}

theorem quiet {f : Sem L .o} (s : ∀ d, slotIndices (f d) = [])
    (y : ∀ d, (outerSummary (f d)).2 = []) : Pass k T f := by
  intro n
  rw [s,y]
  exact ⟨(fun i h => False.elim (List.not_mem_nil h)),no_sites _ _⟩

theorem allocation (l : L) : HeadOK k L T HOM.A (allocS l) := by
  intro state _ cb q n
  have p : Charged k (some n :: some n :: some n :: some n :: none :: T)
      (cb (stateS (some n)) (fieldS n .o) (fieldS n .v) (fieldS n .u) (fieldS n .r)) :=
    q _ _ (.state (some n)) _ _ (.field n .o) _ _ (.field n .v) _ _ (.field n .u) _ _ (.field n .r)
  obtain ⟨s,h⟩ := p.1 (n+1)
  constructor
  · intro i g r
    have j := s i g (Nat.lt_succ_of_lt r)
    simpa [Nat.ne_of_lt r] using j
  · simp only [allocS,outerSummary,List.length_cons]
    rw [show ∀ a : Nat, n + (a+1) = n+1+a from fun a => by omega]
    exact h

theorem reading : HeadOK k L T HOM.R readerS := by
  intro s _ o q v _ u _ r _ n
  have p : Charged k (none :: T) (o (pinS n .zero)) := q _ _ (.pin n .zero)
  refine ⟨(fun i h => False.elim (List.not_mem_nil h)),?_⟩
  intro ys d h b
  exact p.2 (n+1) ys d h (fun i r => Nat.lt_succ_of_lt (b i r))

theorem field (w : HOM.Channel) (m : some n ∈ T) : HeadOK k L T HOM.U (fieldS n w) := by
  intro x h d
  refine ⟨?_,no_sites _ _⟩
  intro i e r
  rcases List.mem_cons.mp e with j|j
  · exact j.symm ▸ m
  · exact (h.1 d).1 i j r

theorem role {f : Sem L b} {j : Option Nat} (r : Role L b f j)
    (m : ∀ i, j = some i → some i ∈ T) : HeadOK k L T b f := by
  cases r with
  | pin n b => exact quiet (fun _ => rfl) (fun _ => rfl)
  | state => exact fun _ _ _ _ _ _ => quiet (fun _ => rfl) (fun _ => rfl)
  | reader => exact reading
  | alloc l => exact allocation l
  | field n w => exact field w (m _ rfl)

end Matching.Scan.Track
