import ScanLimitLine

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
open TypedSpines (arrows)
variable {g ts : List GT}

abbrev RowValue := List Data × Bool
abbrev rowCode := Printer.rowCode

def checks (p : Input) (dom z step v : Data) :=
  (render (value dom z step) (reduce p)).all (accepts z step v)

theorem checks_tag (p : Input) (c : Tab C) (u : Constants (Flat C)) (v : V C (Kind (reduce p))) :
    checks p c.tag (c.enc (u O 0)) ((c.fn c).enc (u D 1))
      ((c.atTy (Kind (reduce p))).enc v) = true ↔
      ∀ r ∈ (reduce p).equations, eval u (extend v (noneEnv C)) (item r).input =
        eval u (noneEnv C) (item r).goal := by
  rw [checks,render,List.all_eq_true]
  constructor
  · exact fun h r y => (accepts_tag c u r v).mp (h _ (List.mem_map.mpr ⟨r,y,rfl⟩))
  · intro h y m
    obtain ⟨r,d,rfl⟩ := List.mem_map.mp m
    exact (accepts_tag c u r v).mpr (h r d)

variable {z s v d : X → Data}

theorem eff_accepts {r : X → RowValue} (hz : Effective i id z) (hs : Effective i id s)
    (hv : Effective i id v) (hr : Effective i rowCode r) :
    Effective i Data.bit (fun x => accepts (z x) (s x) (v x) (r x)) := by
  have arg := eff_snd unitCode (pairCode id id)
  have applied := eff_foldl (op := fun _ => get) unitCode id id
    (eff_get (eff_first arg) (eff_second arg)) (eff_first hr) hv (eff_const _ _ ())
  exact eff_eq applied (eff_cond (eff_second hr) (eff_get hs hz) hz)

theorem eff_checks {p : X → Input} (hp : Effective i inputCode p) (hd : Effective i id d)
    (hz : Effective i id z) (hs : Effective i id s) (hv : Effective i id v) :
    Effective i Data.bit (fun x => checks (p x) (d x) (z x) (s x) (v x)) := by
  have rendered := render_eff i (fun x => value (d x) (z x) (s x)) (fun t => value_eff hd hz hs t)
  have rs := eff_comp (eff_prod hp (eff_id i)) rendered
  have env := eff_fst i (pairCode Data.bit rowCode)
  have arg := eff_snd i (pairCode Data.bit rowCode)
  have step := eff_accepts (eff_comp env hz) (eff_comp env hs) (eff_comp env hv) (eff_second arg)
  apply eff_congr (eff_foldr (op := fun x r b => accepts (z x) (s x) (v x) r && b)
    i rowCode Data.bit (eff_and step (eff_first arg)) rs (eff_const _ _ true) (eff_id i))
  intro x
  unfold checks
  dsimp only [id]
  induction render (value (d x) (z x) (s x)) (reduce (p x)) with
  | nil => rfl
  | cons r rs ih => rw [List.foldr_cons,List.all_cons,ih]

end Matching.Scan.Limit
