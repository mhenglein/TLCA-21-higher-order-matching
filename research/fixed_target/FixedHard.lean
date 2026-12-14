import FixedSlots

/-! Every hard target list admits the two tests. Each left side uses
only symbols already present in its own target. -/
namespace Matching.Fixed.Forest

open Scan (O D P One)
open Adversary.Trim (C one)
open HOM.PCP (Input Solution)
variable {Γ Δ : Ctx} {S T : Ty}

theorem goal_uses (t : Goal) : Uses alphabet (ground t) := by
  induction t with
  | a => exact ⟨atom_ok,by simp [alphabet]⟩
  | c _ ih => exact ⟨⟨unary_ok,by simp [alphabet]⟩,ih⟩
  | p _ _ l r => exact ⟨⟨⟨⟨atom_ok,unary_ok⟩,by simp [alphabet]⟩,l⟩,r⟩

theorem build_uses (p : Input) (w : Pattern) (K : Sig)
    (h : Uses K (ground (out w))) : Uses K (build (Q p) w) := by
  induction w with
  | leaf => exact h
  | unary _ ih => exact ⟨h.1,ih h.2⟩
  | pair _ _ l r => exact ⟨⟨h.1.1,l h.1.2⟩,r h.2⟩
  | zero => exact first_ok h.2 p
  | step => exact second_ok h.2.2 p h.1
  | fork => exact second_ok h.2.2 p h.1

def hardRow (p : Input) (w : Pattern) : Row (U p) := (build (Q p) w,out w)

def instanceOf (ws : List Pattern) (p : Input) : Suite := ⟨U p,ws.map (hardRow p)⟩

def Tight (ts : List Goal) (u : Suite) :=
  targets u = ts ∧ u.arg.order = 5 ∧ One u.arg ∧
  ∀ r ∈ u.rows, ∀ K : Sig, Uses K (ground r.2) → Uses K r.1

theorem tight_within {ts : List Goal} {u : Suite} (h : Tight ts u) :
    Within alphabet u :=
  ⟨h.2.2.1,fun r k => ⟨h.2.2.2 r k _ (goal_uses r.2),goal_uses r.2⟩⟩

theorem tight (ws : List Pattern) (p : Input) : Tight (ws.map out) (instanceOf ws p) := by
  refine ⟨?_,new_order _,new_ok _,?_⟩
  · exact List.map_map
  · intro r k
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp k
    exact build_uses p w

theorem image_fits (ws : List Pattern) (p : Input) (σ : Sub [U p] []) :
    Fits (instanceOf ws p) σ ↔ ∀ w ∈ ws, Holds (sub σ (Q p)) w := by
  change (∀ r ∈ ws.map (hardRow p), Conv (sub σ r.1) (ground r.2)) ↔ _
  simp only [List.forall_mem_map,hardRow,substitute,Holds]

theorem hard_iff (ws : List Pattern) (h : Covers ws) (p : Input) (σ : Sub [U p] []) :
    Fits (instanceOf ws p) σ ↔ Solves (fixed p) σ := by
  rw [image_fits,is_one]
  constructor
  · intro k
    apply tested
    intro z
    obtain ⟨w,i,a⟩ := h z
    exact evidence _ w (k w i) z a
  · exact fun a w _ => all_one _ a w

theorem hard_reduction (ws : List Pattern) (h : Covers ws) (p : Input) :
    Solution p ↔ SolvesAll (instanceOf ws p) :=
  (reduction p).trans (exists_congr (fun σ => (hard_iff ws h p σ).symm))

def PureAll (u : Suite) :=
  ∃ σ, Fits u σ ∧ ∀ {b} (j : Var [u.arg] b), Uses [] (σ j)

theorem pure_hard (ws : List Pattern) (h : Covers ws) (p : Input) :
    Solution p ↔ PureAll (instanceOf ws p) :=
  (pure_reduction p).trans (exists_congr (fun σ =>
    and_congr (hard_iff ws h p σ).symm Iff.rfl))

end Matching.Fixed.Forest
