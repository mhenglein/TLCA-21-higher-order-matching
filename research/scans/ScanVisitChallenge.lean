import ScanVisitDiagonal

namespace Matching.Scan.Visit

open HOM.Computability (Data Eval Effective)
open HOM.Computability.Alphabet (inputCode)
open HOM.Computability.Printing (bitsCode Bits)
open HOM.Computability.Diagonal (selfCards self_iff effective_cards reverseAnswer reverse_iff)
open HOM.PCP (Input reduce Solution)
open MachineDiagonal (Program Finishes initial)

def raw (p : Input) := HOM.BinarySyntax.writeBits (HOM.Surface.write (reduce p))

def equation (p : Input) := bits (instanceOf p)

theorem failed {m : HOM.Matching} {n : Nat} (h : Hard m n) :
    ¬TraceCut.Bound (frame (compile m).rhs) (kind m.parameters) n := by
  obtain ⟨⟨_,o,_⟩,t,l,_,s,_,_,miss⟩ := h
  exact fun g => miss (g t l _ s o)

theorem defeat {write : Input → Bits} {k : Tools} (ok : Ready k write) (c : While)
    (n : Nat) (v : Eval c (bitsCode (write (challenge k c))) (Data.nat n)) :
    Solvable (instanceOf (challenge k c)) ∧ Hard (reduce (challenge k c)) n := by
  obtain ⟨s,m⟩ := outrun ok c n v
  have e := (reduction _).mp s
  exact ⟨e,hard _ e fun h => m (Track.short _ h)⟩

/-- The input is the literal system of closed trials, with one unknown
and the two possible target values. -/
theorem on_rows : ∃ k : Tools, ∀ (c : While) n,
    Eval c (bitsCode (raw (challenge k c))) (Data.nat n) →
    Solvable (instanceOf (challenge k c)) ∧ Hard (reduce (challenge k c)) n := by
  obtain ⟨k,h⟩ := tools (write := raw) HOM.Computability.PCPPrinter.effective
  exact ⟨k,defeat h⟩

theorem on_equation : ∃ k : Tools, ∀ (c : While) n,
    Eval c (bitsCode (equation (challenge k c))) (Data.nat n) →
    Solvable (instanceOf (challenge k c)) ∧ Hard (reduce (challenge k c)) n := by
  obtain ⟨k,h⟩ := tools (write := equation) effective
  exact ⟨k,defeat h⟩

theorem no_groups (c : While) :
    ¬ ∀ p, ∃ n, Eval c (bitsCode (equation p)) (Data.nat n) ∧
      (Solvable (instanceOf p) →
        TraceCut.Bound (frame (instanceOf p).rhs) (kind (reduce p).parameters) n) := by
  intro h
  obtain ⟨k,v⟩ := on_equation
  obtain ⟨n,r,w⟩ := h (challenge k c)
  obtain ⟨s,b⟩ := v c n r
  exact failed b (w s)

end Matching.Scan.Visit
