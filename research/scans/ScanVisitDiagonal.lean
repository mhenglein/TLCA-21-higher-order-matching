import ScanVisitDemand

namespace Matching.Scan.Visit

open HOM.Computability (Data Eval Effective)
open HOM.Computability.Alphabet (inputCode)
open HOM.Computability.Printing (bitsCode Bits)
open HOM.Computability.Diagonal (selfCards self_iff effective_cards reverseAnswer reverse_iff)
open HOM.PCP (Input reduce Solution)
open MachineDiagonal (Program Finishes initial)

abbrev While := HOM.Computability.Code

/-- Fixed finite programs to build the self-application table, print
the instance, and search through a given number of tiles. -/
structure Tools where
  cards : While
  print : While
  test : While

def check (k : Tools) (c : While) : While :=
  .seq k.cards (.seq (.pair .input (.seq k.print c)) k.test)

def challenge (k : Tools) (c : While) : Input :=
  selfCards (HOM.Computability.Code.seq (check k c) reverseAnswer).write

def Ready (k : Tools) (write : Input → Bits) :=
  (∀ x, Eval k.cards x (inputCode (selfCards x))) ∧
  (∀ p, Eval k.print (inputCode p) (bitsCode (write p))) ∧
  ∀ p n, Eval k.test (.pair (inputCode p) (Data.nat n)) (Data.bit (Bounded.search p n))

theorem tools {write : Input → Bits} (w : Effective inputCode bitsCode write) :
    ∃ k, Ready k write := by
  obtain ⟨a,x⟩ := effective_cards
  obtain ⟨b,y⟩ := w
  obtain ⟨c,z⟩ := Bounded.search_eff
  exact ⟨⟨a,b,c⟩,x,y,fun p n => z (p,n)⟩

/-- At the challenge table a single numerical answer suffices to
force a miss. No totality hypothesis or running-time bound is used. -/
theorem outrun {write : Input → Bits} {k : Tools} (ok : Ready k write) (c : While)
    (n : Nat) (v : Eval c (bitsCode (write (challenge k c))) (Data.nat n)) :
    Solution (challenge k c) ∧ ¬Short (challenge k c) n := by
  let d := HOM.Computability.Code.seq (check k c) reverseAnswer
  let p := challenge k c
  have e : Eval (check k c) d.write (Data.bit (Bounded.search p n)) :=
    .seq (ok.1 _) (.seq (.pair .input (.seq (ok.2.1 p) v)) (ok.2.2 p n))
  have neg : Solution p ↔ Bounded.search p n = false := by
    rw [show Solution p ↔ _ from self_iff d,← reverse_iff]
    constructor
    · rintro ⟨y,r⟩
      unfold d at r
      cases r with
      | seq t u =>
        cases Eval.unique e t
        exact ⟨y,u⟩
    · rintro ⟨y,r⟩
      exact ⟨y,.seq e r⟩
  have miss : ¬Short p n := fun s => by
    have a := (Bounded.search_iff p n).mpr s
    rw [neg.mp s.solution] at a
    contradiction
  exact ⟨neg.mpr (Bool.eq_false_iff.mpr fun b => miss ((Bounded.search_iff p n).mp b)),miss⟩

end Matching.Scan.Visit
