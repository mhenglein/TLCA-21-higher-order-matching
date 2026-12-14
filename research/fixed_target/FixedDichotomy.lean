import FixedForestBits

/-! A classification for every fixed list of constructor targets.
The positive algorithm is uniform in the list. For every other list,
no tape machine works even on the tight order-five inputs. -/
namespace Matching.Fixed.Forest

open Scan (O D P One)
open Adversary.Trim (C one)
open HOM.PCP (Input Solution)
variable {Γ Δ : Ctx} {S T : Ty}
open Scan (ty term)
open HOM.BinarySyntax (Shape)
open HOM.Computability (Effective eff_const eff_congr)
open HOM.Computability.Printing (Bits bitsCode emit node emit_node eff_node eff_app)
open HOM.Computability.Alphabet (inputCode)
open MachineDiagonal (Program)

theorem build_bits (w : Pattern) :
    Effective inputCode bitsCode (fun p => emit (term (build (Q p) w))) := by
  induction w with
  | leaf => exact eff_const _ _ (emit (term (base (Γ := []))))
  | unary t ih =>
    apply eff_congr (eff_app (eff_const _ _ (emit (term (succ (Γ := []))))) ih)
    intro p
    exact (Print.put_app succ (build (Q p) t)).symm
  | pair _ _ l r =>
    apply eff_congr (Scan.side_eff l r)
    intro p
    exact (Scan.paired _ _).symm
  | zero => exact Print.first_bits
  | step => exact Print.second_bits (@succ) (fun _ => rfl)
  | fork => exact Print.second_bits (@branch) (fun _ => rfl)

theorem list_bits (ws : List Pattern) :
    Effective inputCode bitsCode (fun p => emit (rowsShape (ws.map (hardRow p)))) := by
  induction ws with
  | nil => exact eff_const _ _ (emit (.leaf 0))
  | cons w ws ih =>
    have here := eff_node (build_bits w) (eff_const _ _ (emit (term (ground (out w)))))
    apply eff_congr (eff_node here ih)
    intro p
    rw [List.map_cons,rowsShape,emit_node,emit_node]
    rfl

theorem image_bits (ws : List Pattern) :
    Effective inputCode bitsCode (fun p => bits (instanceOf ws p)) := by
  apply eff_congr (eff_node Print.unknown (list_bits ws))
  intro p
  exact (emit_node _ _).symm

theorem hard_fixed (ts : List Goal) (h : ¬ Easy ts) (d : Program) :
    ¬ ∀ u, Tight ts u → DecidesAt d (bits u) (SolvesAll u) := by
  obtain ⟨ws,rfl,k⟩ := cover ts h
  exact fun a => no_machine (image_bits ws) (hard_reduction ws k) d (fun p => a _ (tight ws p))

theorem hard_pure (ts : List Goal) (h : ¬ Easy ts) (d : Program) :
    ¬ ∀ u, Tight ts u → DecidesAt d (bits u) (PureAll u) := by
  obtain ⟨ws,rfl,k⟩ := cover ts h
  exact fun a => no_machine (image_bits ws) (pure_hard ws k) d (fun p => a _ (tight ws p))

def language (ts : List Goal) (bs : Bits) :=
  ∃ u, read bs = some u ∧ targets u = ts ∧ Within alphabet u ∧ SolvesAll u

theorem hard_language (ts : List Goal) (h : ¬ Easy ts) (d : Program) :
    ¬ HOM.BinarySyntax.DecidesLanguage d (language ts) := by
  intro k
  apply hard_fixed ts h d
  intro u v
  obtain ⟨out,r,e⟩ := k (bits u)
  exact ⟨out,r,e.trans (by simp [language,read_bits,v.1,tight_within v])⟩

theorem classify (ts : List Goal) :
    (Easy ts ∧ ∀ u, targets u = ts → Within alphabet u → (solve u = true ↔ SolvesAll u)) ∨
    (¬ Easy ts ∧ ∀ d : Program, ¬ ∀ u, Tight ts u → DecidesAt d (bits u) (SolvesAll u)) := by
  by_cases e : Easy ts
  · exact Or.inl ⟨e,fun u k m => solve_easy u m (k.symm ▸ e)⟩
  · exact Or.inr ⟨e,hard_fixed ts e⟩

end Matching.Fixed.Forest
