import ScanChargeTerms

namespace Matching.Scan.Track

open HOM.Extraction (Sem SEnv Body stateS allocS readerS fieldS pinS slotIndices outerSummary evalS)
open Live (width refs narrow)
variable {L : Type} {Γ : Ctx} {a : Ty} {b : GT} {k n i : Nat} {T : List (Option Nat)}

open HOM.Extraction (feed reify activeSites activeWord)
open TypedSpines (arrows)
open HOM (unknown tail)

theorem transport_term {a b : GT} {g : List GT} (p : SEnv L g) (e : a = b) (t : GTm g a)
    (h : Operand k L a T (evalS t p)) :
    Operand k L b T (evalS (cast (congrArg (GroundConversion.Term g) e) t) p) := by
  cases e
  exact h

theorem feed_cost (ls : List L) {f : Sem L (arrows (tail ls))}
    (h : Operand k L (arrows (tail ls)) T f) :
    ∃ U, Charged k U (feed ls f) := by
  induction ls generalizing T with
  | nil => exact ⟨none :: T,h _ _ .reader⟩
  | cons i ls ih => exact ih (T := none :: T) (f := f (allocS i)) (h _ _ (.alloc i))

theorem reified (ls : List L) (t : Tm [] (mono (unknown ls))) (l : Long t)
    (w : narrow k t = true) :
    AtMost k (outerSummary (reify ls (recover t))).1.length
      (outerSummary (reify ls (recover t))).2 := by
  let z : SEnv L [] := fun i => nomatch i
  have v := ((checks L t w) z (fun _ => none) [] (fun x => nomatch x)
    (fun _ h => False.elim (Nat.not_lt_zero _ (Live.in_scope h)))).1 l
  have y : Operand k L (unknown ls) [] (evalS (recover t) z) :=
    transport_term z (retract _) _ v
  obtain ⟨_,p,_⟩ := feed_cost (T := [none]) ls (f := evalS (recover t) z (stateS none))
    (y _ _ (.state none))
  have a := (p 0).2
  rw [Nat.zero_add] at a
  exact a

theorem cost {s : Body L} (d : L) (h : AtMost k (outerSummary s).1.length (outerSummary s).2) :
    (activeWord s d).length ≤ k := by
  unfold activeWord
  rw [List.length_map]
  apply h
  · exact (List.nodup_range' (s := 0) (n := (outerSummary s).1.length) 1).filter _
  · exact fun _ q => of_decide_eq_true (List.mem_filter.mp q).2
  · intro i u
    obtain ⟨j,h,rfl⟩ := List.mem_range'.mp (List.mem_filter.mp u).1
    simpa only [Nat.one_mul,Nat.zero_add] using h

end Matching.Scan.Track
