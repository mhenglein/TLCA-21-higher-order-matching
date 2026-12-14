import AdvPlanExit

/-! Enumerate the finite root tests. There are two free choices of
colour in a mixed or grouped root row, one for each initial slot. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

def start (B : Board D) (b : Bool) := begin B.ghost (B.game b).initial
def request (B : Board D) : Demand D 1 := fun b v => v = start B b

theorem winning_iff (B : Board D) : Winning B (request B) ↔ common B :=
  ⟨fun ⟨p,h⟩ => ⟨p,fun i => h i _ rfl⟩,
    fun ⟨p,h⟩ => ⟨p,fun i v e => (show v = start B i from e).symm ▸ h i⟩⟩

def profiles (P : Palette D) : List (Env D 1) := P.pairs.map (fun p => begin p.1 p.2)

theorem complete (P : Palette D) (v : Env D 1) : v ∈ profiles P := by
  refine List.mem_map.mpr ⟨(v none,v (some 0)),P.covers _,?_⟩
  funext j
  rcases j with _|i
  · rfl
  · have k : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

def acceptRows (B : Board D) (P : Palette D) : List (Row D 1) :=
  hi B :: lo B :: game false (start B false) :: game true (start B true) ::
    (profiles P).map mix

def guardRows (P : Palette D) : List (Row D 1) :=
  P.all.flatMap (fun c => same c :: (profiles P).map (group c))

theorem acceptRows_iff (B : Board D) (P : Palette D) (r : Row D 1) :
    r ∈ acceptRows B P ↔ Hit B (request B) r := by
  constructor
  · intro h
    simp only [acceptRows,List.mem_cons,List.mem_map] at h
    rcases h with rfl|rfl|rfl|rfl|⟨u,_,rfl⟩
    · exact .high
    · exact .low
    · exact .game _ _ rfl
    · exact .game _ _ rfl
    · exact .mix u
  · intro h
    cases h with
    | high | low => simp [acceptRows]
    | mix u =>
      simp only [acceptRows,List.mem_cons,List.mem_map]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u,complete P _,rfl⟩)))
    | game b v e =>
      unfold request at e
      subst v
      cases b <;> simp [acceptRows]

theorem guardRows_iff (P : Palette D) (r : Row D 1) : r ∈ guardRows P ↔ Paths.Neg r := by
  simp only [guardRows,List.mem_flatMap,List.mem_map,List.mem_cons]
  constructor
  · rintro ⟨c,_,rfl|⟨v,_,rfl⟩⟩
    · exact .same c
    · exact .group c v
  · intro h
    cases h with
    | same c => exact ⟨c,P.full c,.inl rfl⟩
    | group c u => exact ⟨c,P.full c,.inr ⟨u,complete P u,rfl⟩⟩

structure Trial (D : Type) where
  row : Row D 1
  input : Level
  goal : Level

def trials (B : Board D) (P : Palette D) : List (Trial D) :=
  ⟨kill B,two,one⟩ ::
    ((acceptRows B P).flatMap (fun r => [⟨r,one,one⟩,⟨r,two,two⟩]) ++
    (guardRows P).map (fun r => ⟨r,one,one⟩))

theorem all_trials (B : Board D) (P : Palette D) (F : Trial D → Prop) :
    (∀ j ∈ trials B P, F j) ↔
    F ⟨kill B,two,one⟩ ∧
    (∀ r, Hit B (request B) r → F ⟨r,one,one⟩ ∧ F ⟨r,two,two⟩) ∧
    (∀ r, Paths.Neg r → F ⟨r,one,one⟩) := by
  have e : (∀ j ∈ [], F j) ↔ True := by simp
  simp only [trials,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,e,and_true,acceptRows_iff,guardRows_iff]

end Matching.Adversary.Arena.Code
