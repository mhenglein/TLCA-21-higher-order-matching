import CompleteHeadRate
import Layer

namespace Matching.CompleteHead
open Visibility

variable {Γ : Ctx} {a : Ty} {K : Sig} {P : Problem}

def GoodPlans (K : Sig) (ps : Plans Γ) := ∀ {a} (x : Var Γ a), Valid K a (ps x)
def Normal (K : Sig) (σ : Sub Γ []) :=
  ∀ {a} (x : Var Γ a), Long (σ x) ∧ Uses K (σ x)

def hits : {Γ : Ctx} → Plans Γ → Sub Γ [] → Nat
  | [], _, _ => 0
  | _ :: _, ps, σ => uses noLabels (ps .vz) (σ .vz) +
      hits (fun i => ps (.vs i)) (fun i => σ (.vs i))

def bill : {Γ : Ctx} → Plans Γ → Sub Γ [] → Nat
  | [], _, _ => 0
  | a :: _, ps, σ => pay a (ps .vz) (charge emptyRates (σ .vz)) +
      bill (fun i => ps (.vs i)) (fun i => σ (.vs i))

def vary (j : Mode) : {Γ : Ctx} → Plans Γ → Sub Γ [] → Nat → Sub Γ []
  | [], _, _, _ => empty
  | _ :: _, ps, σ, n =>
    push (change j n noLabels (ps .vz) (σ .vz)) (vary j (fun i => ps (.vs i))
      (fun i => σ (.vs i)) (n + uses noLabels (ps .vz) (σ .vz)))

theorem unvaried (ps : Plans Γ) (σ : Sub Γ []) (n : Nat) : @vary none Γ ps σ n = @σ := by
  induction Γ generalizing n with
  | nil => exact empty_unique _ _
  | cons _ _ ih =>
    funext _ i
    cases i with
    | vz => exact unchanged _ _ _ _
    | vs i =>
      exact congrFun (congrFun (ih (fun i => ps (.vs i)) (fun i => σ (.vs i))
        (n + uses noLabels (ps .vz) (σ .vz))) _) i

theorem uses_le (ps : Plans Γ) (σ : Sub Γ []) (x : Var Γ a) :
    uses noLabels (ps x) (σ x) ≤ hits ps σ := by
  induction x with
  | vz => exact Nat.le_add_right _ _
  | vs _ ih =>
    exact Nat.le_trans (ih (fun i => ps (.vs i)) (fun i => σ (.vs i))) (Nat.le_add_left _ _)

theorem discount {ps : Plans Γ} {σ : Sub Γ []} (ok : GoodPlans K ps) (g : Normal K σ)
    (j n : Nat) : ∃ τ : Sub Γ [], Normal K τ ∧
      (∀ {a} (i : Var Γ a), Conv (vary (some j) ps σ n i) (τ i)) ∧
      bill ps τ + saved j n (hits ps σ) ≤ bill ps σ := by
  induction Γ generalizing n with
  | nil =>
    refine ⟨@empty [],?_,?_,?_⟩
    · intro _ i; cases i
    · intro _ i; cases i
    have s : saved j n 0 = 0 := by unfold saved; split <;> omega
    rw [hits,s]
    exact Nat.le_refl _
  | cons a Γ ih =>
    obtain ⟨v,l,u,c,r⟩ := replace (ok .vz) (g .vz).1 (g .vz).2 j n
    obtain ⟨τ,h,q,d⟩ := ih (ps := fun i => ps (.vs i)) (σ := fun i => σ (.vs i))
      (fun i => ok (.vs i)) (fun i => g (.vs i)) (n + uses noLabels (ps .vz) (σ .vz))
    refine ⟨push v τ,?_,?_,?_⟩
    · intro _ x
      cases x with
      | vz => exact ⟨l,u⟩
      | vs x => exact h x
    · intro _ x
      cases x with
      | vz => exact c
      | vs x => exact q x
    · rw [bill,hits,split_saved,Nat.add_add_add_comm]
      exact Nat.add_le_add r d

def Minimal (P : Problem) (ps : Plans P.unknowns) (σ : Candidate P) :=
  (Solves P σ ∧ Normal P.alphabet σ) ∧
    ∀ τ, Solves P τ ∧ Normal P.alphabet τ → bill ps σ ≤ bill ps τ

theorem minimize (ps : Plans P.unknowns) (s : Solvable P) : ∃ σ, Minimal P ps σ := by
  obtain ⟨_,hit⟩ := (eventually P).mp s
  obtain ⟨σ,e,g⟩ := search_iff.mp hit
  exact least (bill ps) (ok := fun τ => Solves P τ ∧ Normal P.alphabet τ)
    ⟨σ,e,fun i => ⟨(g i).1,(g i).2.1⟩⟩

theorem essential {ps : Plans P.unknowns} {σ : Candidate P} (g : GoodPlans P.alphabet ps)
    (h : Minimal P ps σ) (j : Nat) (s : Solves P (vary (some j) ps σ 0)) : hits ps σ ≤ j := by
  obtain ⟨τ,f,c,d⟩ := discount g h.1.2 j 0
  have e : Solves P τ := (sub_congr P.lhs _ _ c).symm.trans s
  have := h.2 τ ⟨e,f⟩
  have l := Nat.le_trans d this
  have u := Nat.le_of_add_le_add_left (show bill ps τ + saved j 0 (hits ps σ) ≤ bill ps τ + 0 from l)
  unfold saved at u
  split at u <;> omega

end Matching.CompleteHead
