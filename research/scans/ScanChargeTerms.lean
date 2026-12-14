import ScanChargeRoles

namespace Matching.Scan.Track

open HOM.Extraction (Sem SEnv Body stateS allocS readerS fieldS pinS slotIndices outerSummary evalS)
open Live (width refs narrow)
variable {L : Type} {Γ : Ctx} {a : Ty} {b : GT} {k n i : Nat} {T : List (Option Nat)}

def Checks (t : Tm Γ a) (L : Type) (k : Nat) :=
  ∀ (p : SEnv L (Γ.map forget)) (tag : Tag) (T : List (Option Nat)),
    Tracks (Γ := Γ) p tag → Named t tag T →
    (Long t → Operand k L (forget a) T (evalS (collapse t) p)) ∧
    (Head t → HeadOK k L T (forget a) (evalS (collapse t) p))

theorem conclude (t : Tm Γ a) (p : SEnv L (Γ.map forget)) (tag : Tag)
    (w : narrow k t = true) (m : Named t tag T)
    (v : Long t → Head t)
    (h : ∀ U, Named t tag U → Head t → HeadOK k L U (forget a) (evalS (collapse t) p)) :
    (Long t → Operand k L (forget a) T (evalS (collapse t) p)) ∧
    (Head t → HeadOK k L T (forget a) (evalS (collapse t) p)) := by
  refine ⟨?_,h _ m⟩
  intro l
  cases l with
  | @base Γ i t g =>
    have small : Named t tag ((Live.active t).map tag) :=
      fun j x => List.mem_map.mpr ⟨_,Live.mem.mpr x,rfl⟩
    have inc : (Live.active t).map tag ⊆ T := by
      intro y j
      obtain ⟨x,r,rfl⟩ := List.mem_map.mp j
      exact m _ (Live.mem.mp r)
    exact charge (h _ small g) (by rw [List.length_map]; exact Live.root w) inc
  | lam l => cases v (.lam l)

theorem ground_no {v : Sem L .o} (h : Role L .o v (some i)) : False := by cases h

theorem checks (L : Type) (t : Tm Γ a) (w : narrow k t = true) : Checks t L k := by
  induction t with
  | @var Γ a x =>
    intro p tag T r m
    apply conclude _ p tag w m (by intro l; cases l; assumption)
    intro U h _
    apply role (r x)
    intro i e
    cases a with
    | atom j =>
      have z := r x
      rw [e] at z
      exact False.elim (ground_no z)
    | arr =>
      rw [← e]
      exact h _ List.mem_cons_self
  | con i =>
    intro p tag T r m
    exact conclude _ p tag w m (by intro l; cases l; assumption) (fun _ _ _ => constant_head _ _ _)
  | app f x l s =>
    intro p tag T r m
    apply conclude _ p tag w m (by intro l; cases l; assumption)
    intro U h g
    cases g with
    | app a b =>
      obtain ⟨v,u⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp w).2
      unfold Named at h
      rw [refs] at h
      have e : Named f tag U := fun i y => h _ (List.mem_append.mpr (.inl y))
      have z : Named x tag U := fun i y => h _ (List.mem_append.mpr (.inr y))
      exact (l v p tag U r e).2 a _ ((s u p tag U r z).1 b)
  | lam t ih =>
    intro p tag T r m
    refine ⟨?_,by intro h; cases h⟩
    intro h
    cases h with
    | lam u =>
      intro x j r'
      exact (ih ((Bool.and_eq_true _ _).mp w).2 _ _ _ (under r r') (bind m j)).1 u

end Matching.Scan.Track
