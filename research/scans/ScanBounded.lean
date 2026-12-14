import ScanBoundedWords

namespace Matching.Scan

open HOM.PCP (Input Solution)
open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open HOM.Computability.Alphabet (tileCode inputCode eff_upper eff_lower)

namespace Bounded

abbrev tableCode := Data.list wordsCode

theorem prepend_eff :
    Effective (pairCode tileCode wordsCode) wordsCode (fun p => prepend p.1 p.2) := by
  have t := eff_fst tileCode wordsCode
  have w := eff_snd tileCode wordsCode
  have h := eff_prod (eff_append (eff_comp t eff_upper) (eff_first w))
    (eff_append (eff_comp t eff_lower) (eff_second w))
  exact h

theorem round_eff :
    Effective (pairCode inputCode tableCode) tableCode (fun p => round p.1 p.2) := by
  have all := eff_cons (eff_const _ wordsCode ([],[])) (eff_fst tableCode tileCode)
  have step := eff_map (op := prepend) tileCode wordsCode wordsCode prepend_eff
    all (eff_snd tableCode tileCode)
  exact eff_flatMap (op := fun xs t => (([],[]) :: xs).map (prepend t))
    tableCode tileCode wordsCode step (eff_fst inputCode tableCode) (eff_snd inputCode tableCode)

theorem options_eff :
    Effective (pairCode inputCode Data.nat) tableCode (fun p => options p.1 p.2) := by
  have env := eff_fst inputCode (pairCode tableCode unitCode)
  have old := eff_first (eff_snd inputCode (pairCode tableCode unitCode))
  have step := eff_comp (eff_prod env old) round_eff
  have loop := eff_foldr (op := fun p _ => round p) inputCode unitCode tableCode step
    (eff_unary (eff_snd inputCode Data.nat)) (eff_const _ tableCode []) (eff_fst inputCode Data.nat)
  apply eff_congr loop
  rintro ⟨p,n⟩
  change (List.replicate n ()).foldr (fun _ => round p) [] = options p n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.foldr_cons,ih,options]

theorem search_eff :
    Effective (pairCode inputCode Data.nat) Data.bit (fun p => search p.1 p.2) :=
  eff_comp options_eff any_eff

end Bounded

/-- Even if the answer on unsolvable tables is arbitrary, a program
that always returns a sufficient length would decide binary PCP. -/
theorem no_short (c : Code) :
    ¬ ∀ p : Input, ∃ n, Eval c (inputCode p) (Data.nat n) ∧ (Solution p → Short p n) := by
  intro h
  obtain ⟨test,q⟩ := Bounded.search_eff
  apply Diagonal.no_pcp_program (.seq (.pair .input c) test)
  intro p
  obtain ⟨n,e,w⟩ := h p
  exact ⟨Bounded.search p n,.seq (.pair .input e) (q (p,n)),
    (Bounded.search_iff p n).trans ⟨Short.solution,w⟩⟩

end Matching.Scan
