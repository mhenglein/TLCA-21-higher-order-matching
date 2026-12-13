import TypeMaps
import Mixed

/-! Lowering the types of the unknowns leaves the target and
    rigid constants unchanged. Every occurrence sees one common map. -/
namespace Matching.PathWords

variable {Γ : Ctx} {a : Ty} {P : Problem}

def index (p : Paths) : {Γ : Ctx} → {a : Ty} → Var Γ a →
    Var (Γ.map (trim p)) (trim p a)
  | _, _, .vz => .vz
  | _, _, .vs j => .vs (index p j)

def restore (p : Paths) (Γ : Ctx) : Sub Γ (Γ.map (trim p)) :=
  fun {a} j => .app (lift (maps a p).unpack) (.var (index p j))

def packed (p : Paths) : (Γ : Ctx) → Sub Γ [] → Sub (Γ.map (trim p)) []
  | [], _ => empty
  | a :: Γ, σ => push (.app (maps a p).pack (σ .vz))
      (packed p Γ (fun j => σ (.vs j)))

theorem component (p : Paths) (σ : Sub Γ []) (j : Var Γ a) :
    packed p Γ σ (index p j) = .app (maps a p).pack (σ j) := by
  induction j with
  | vz => rfl
  | vs j ih => exact ih (fun i => σ (.vs i))

theorem observe (p : Paths) (σ : Sub Γ []) (j : Var Γ a) :
    value (sub (packed p Γ σ) (restore p Γ j)) = (maps a p).round (value (σ j)) := by
  rw [value,eval_sub,restore]
  simp only [eval,lifted]
  erw [component p σ j]
  rfl

def reduced (P : Problem) : Problem :=
  ⟨P.unknowns.map (trim (budget P)),P.result,sub (restore (budget P) _) P.lhs,P.rhs⟩

theorem forward (σ : Candidate P) (s : Solves P σ) :
    Solves (reduced P) (packed (budget P) P.unknowns σ) := by
  change Conv (sub (packed _ _ σ) (sub (restore _ _) P.lhs)) P.rhs
  rw [sub_sub]
  apply preserve P σ _ s
  intro a j
  change Rel a _ (value (σ j)) (value (sub _ _))
  rw [observe]
  exact project _ _ _ (term (σ j) _ _ (by intro _ x; cases x)) (.id _)

theorem backward (τ : Candidate (reduced P)) (s : Solves (reduced P) τ) :
    Solves P (fun j => sub τ (restore (budget P) _ j)) := by
  change Conv (sub τ (sub (restore (budget P) _) P.lhs)) P.rhs at s
  erw [sub_sub] at s
  exact s

theorem equivalent (P : Problem) : Solvable (reduced P) ↔ Solvable P :=
  ⟨fun ⟨τ,e⟩ => ⟨_,backward τ e⟩,fun ⟨σ,e⟩ => ⟨_,forward σ e⟩⟩

open AtomPath

theorem passes_trim (a : Ty) (k : Bool) (h : passes k a = true) (p : Paths) :
    passes k (trim p a) = true := by
  induction a generalizing k p with
  | atom => rfl
  | arr a b l r =>
    rw [arrow]
    cases k with
    | true =>
      obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
      split
      · exact (Bool.and_eq_true _ _).mpr ⟨l false u _,r true v _⟩
      · exact r true v _
    | false =>
      rw [passes,Bool.and_eq_true,Bool.and_eq_true] at h
      split
      · rw [passes,Bool.and_eq_true,Bool.and_eq_true,result,result]
        refine ⟨?_,l true h.2.1 _,r false h.2.2 _⟩
        simp only [Bool.or_eq_true,decide_eq_true_eq] at h ⊢
        exact h.1.imp_left (Nat.le_trans (size _ a))
      · exact r false h.2.2 _

def accepts (P : Problem) := sorted (reduced P)
def solve (P : Problem) := solveSorted (reduced P)

theorem includes (h : sorted P = true) : accepts P = true := by
  apply List.all_eq_true.mpr
  intro b m
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp m
  exact passes_trim _ _ (List.all_eq_true.mp h _ k) _

theorem decision (h : accepts P = true) : solve P = true ↔ Solvable P :=
  (solveSorted_iff h).trans (equivalent _)

end Matching.PathWords
