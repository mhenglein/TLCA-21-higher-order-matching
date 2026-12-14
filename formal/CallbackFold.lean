import CallbackDraw
import TraceCutProbe

namespace Matching.Callback

open TraceCut (Trial)
open CompleteHead (Rates charge normalize least)

def onTrial (p : Trial Γ) : Env Γ := fun x => value false (names false) (p.give x)

def bill (ps : List (Trial Γ)) (t : Tm Γ (O i)) :=
  (ps.map (fun p => costOf (nf (sub p.give t)))).sum

def Matches (ps : List (Trial Γ)) (t u : Tm Γ (O i)) :=
  ∀ p ∈ ps, Conv (sub p.give t) (sub p.give u)

variable {Γ : Ctx} {i n M : Nat} {B : Labels Γ} {A : Sig}
  {ps : List (Trial Γ)} {t u : Tm Γ (O i)} {X : Batch Γ (O i)}

theorem Matches.price (h : Matches ps t u) : bill ps t = bill ps u := by
  unfold bill
  apply congrArg List.sum
  apply List.map_congr_left
  intro p m
  rw [(h p m).same_nf]

theorem charge_one (p : Trial Γ) (o : X none = t) (h : Paid (readings (onTrial p) X)) :
    ∃ L : List Nat, L.length ≤ costOf (nf (sub p.give t)) ∧
      ∀ j, j ∉ L → Conv (sub p.give t) (sub p.give (X (some j))) := by
  obtain ⟨L,b,v⟩ := h
  have r (k : Mode) : value false (names false) (sub p.give (X k)) = readings (onTrial p) X k :=
    value_sub _ _ _
  refine ⟨L,?_,?_⟩
  · rw [← o]
    have q := score_nf (sub p.give (X none))
    rw [r none] at q
    exact Nat.le_trans b q
  · intro j z
    rw [← o]
    exact value_injective (c := false) ((r none).trans ((v j z).symm.trans (r _).symm))

theorem charge_list (o : X none = t) (h : ∀ p ∈ ps, Paid (readings (onTrial p) X)) :
    ∃ L : List Nat, L.length ≤ bill ps t ∧
      ∀ j, j ∉ L → Matches ps t (X (some j)) := by
  induction ps with
  | nil => exact ⟨[],Nat.zero_le _,by intro _ _ _ m; cases m⟩
  | cons p ps ih =>
    obtain ⟨L,b,g⟩ := charge_one p o (h p List.mem_cons_self)
    obtain ⟨N,e,v⟩ := ih (fun _ t => h _ (List.mem_cons_of_mem _ t))
    refine ⟨L ++ N,?_,?_⟩
    · rw [List.length_append,bill,List.map_cons,List.sum_cons]
      exact Nat.add_le_add b e
    · intro j z q m
      rcases List.mem_cons.mp m with rfl | m
      · exact g _ (fun t => z (List.mem_append_left _ t))
      · exact v _ (fun t => z (List.mem_append_right _ t)) _ m

theorem improved {r : Rates Γ} (f : Funded B r r) (q : Edits A B true n t X)
    (j : Nat) (l : j < n) :
    ∃ u, Long u ∧ Uses A u ∧ Conv (X (some j)) u ∧
      Nat.lt (charge r u) (charge r t) := by
  obtain ⟨u,b,c,p,w⟩ := normalize (a := O i) (pay := fun x => (x : Nat))
    (fun h => h) f.1 (q.clean (some j))
  exact ⟨u,b,c,p,Nat.lt_of_le_of_lt w (q.cheaper _ l _ _ f)⟩

end Matching.Callback
