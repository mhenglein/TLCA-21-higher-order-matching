import ScanLimitFailure

namespace Matching.Scan.Limit

open HOM.PCP (Input reduce Solution)
open HOM.Computability
open HOM.Computability.Alphabet (inputCode)
open HOM.Computability.Printing (bitsCode)

/-- The program sees both its own description and the input table. -/
def wrapData (z : Data) := Data.pair .nil (.pair z.left (.pair z .nil))
def cards (z : Data) := ProgramCards.cards Universal.machine (wrapData z)
def table (d : Pr) (p : Input) := cards (.pair d.write (inputCode p))

theorem cards_eff : Effective id inputCode cards := by
  have h : Effective id id wrapData :=
    eff_pair (eff_const _ id .nil) (eff_pair (eff_left (eff_id id))
      (eff_pair (eff_id id) (eff_const _ id .nil)))
  exact eff_comp (g := ProgramCards.cards Universal.machine) h
    (ProgramCards.effective_cards Universal.machine)

theorem table_eff (d : Pr) : Effective inputCode inputCode (table d) := by
  have i : Effective inputCode id inputCode := ⟨.input,fun _ => .input⟩
  exact eff_comp (g := cards) (eff_pair (eff_const _ id d.write) i) cards_eff

theorem table_iff (d : Pr) (p : Input) :
    Solution (table d p) ↔ ∃ y, Eval d (.pair d.write (inputCode p)) y :=
  (ProgramCards.halts_cards _ _).symm.trans (Universal.universal d (.pair d.write (inputCode p)))

def codes := pairCode id inputCode

def continueAt (f : Input → Nat → Bool) (z : Data × Input) (n : Nat) :=
  !(Bounded.search z.2 n) && f (cards (codes z)) n

theorem carry {f : Input → Nat → Bool}
    (h : Effective (pairCode inputCode Data.nat) Data.bit (fun z => f z.1 z.2)) :
    Effective (pairCode codes Data.nat) Data.bit (fun x => continueAt f x.1 x.2) := by
  have fresh := eff_snd codes Data.nat
  have base := eff_fst codes Data.nat
  have a := eff_comp (eff_prod (eff_second base) fresh) Bounded.search_eff
  have raw : Effective (pairCode codes Data.nat) id (fun x => codes x.1) := base
  exact eff_and (eff_not a) (eff_comp (eff_prod (eff_comp raw cards_eff) fresh) h)

theorem no_short_iff (p : Input) :
    (∀ n, Bounded.search p n = false) ↔ ¬ Solution p := by
  constructor
  · rintro h ⟨ids,n,e⟩
    have k := (Bounded.search_iff p ids.length).mpr ⟨ids,Nat.le_refl _,n,e⟩
    exact Bool.false_ne_true ((h _).symm.trans k)
  · exact fun h n => Bool.eq_false_iff.mpr fun r => h ((Bounded.search_iff p n).mp r).solution

end Matching.Scan.Limit
