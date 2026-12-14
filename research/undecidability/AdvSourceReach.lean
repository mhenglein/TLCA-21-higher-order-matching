import AdvSourcePhase

/-! A finite directed string rewriting system. The set of copyable
symbols can be read off the initial word and the right sides of rules.
The goal is checked in full, including the final separator. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

variable {a b x y z alphabet : Word} {q u v : Bits} {R : Rules}

def symbols (R : Rules) (x : Word) := x ++ R.flatMap Prod.snd

def program (R : Rules) (x y : Word) : Rx :=
  .seq (putBits (tape x [])) (.seq (.star (phase (symbols R x) R)) (getBits (tape y [])))

def Reaches (R : Rules) (x y : Word) := Path (Step R) x y

theorem step_closed (h : Step R a b) (ha : a ⊆ symbols R z) : b ⊆ symbols R z := by
  obtain ⟨l,r,s,k,rfl,rfl⟩ := h
  obtain ⟨u,v⟩ := List.append_subset.mp ha
  refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨(List.append_subset.mp u).1,?_⟩,v⟩
  intro i e
  exact List.mem_append_right z (List.mem_flatMap.mpr ⟨s,k,e⟩)

theorem phase_forward (h : Path (Using (phase (symbols R z) R)) u q) :
    ∀ a, a ⊆ symbols R z → u = tape a [] → ∃ b, Reaches R a b ∧ q = tape b [] := by
  induction h with
  | stop => exact fun a _ e => ⟨a,.stop,e⟩
  | next k _ ih =>
    rintro a ha rfl
    obtain ⟨c,s,rfl⟩ := (phase_iff ha).mp k
    obtain ⟨b,t,e⟩ := ih _ (step_closed s ha) rfl
    exact ⟨b,.next s t,e⟩

theorem phase_backward (h : Path (Step R) a b) (ha : a ⊆ symbols R z) :
    Path (Using (phase (symbols R z) R)) (tape a []) (tape b []) := by
  induction h with
  | stop => exact .stop
  | next s _ ih =>
    exact .next ((phase_iff ha).mpr ⟨_,s,rfl⟩) (ih (step_closed s ha))

theorem reach_iff : Reaches R x y ↔ Using (program R x y) [] [] := by
  have hx : x ⊆ symbols R x := List.subset_append_left _ _
  simp only [program,seq_iff,put_bits,get_bits,List.nil_append,List.append_nil,
    exists_eq_right,star_iff]
  constructor
  · exact fun h => ⟨_,rfl,phase_backward h hx⟩
  · rintro ⟨_,rfl,h⟩
    obtain ⟨b,t,e⟩ := phase_forward h _ hx rfl
    exact (tape_inj.mp e).symm ▸ t

theorem recognizes_iff {P : Controller} (h : Recognizes P (program R x y)) :
    Reaches R x y ↔ acceptsQueue P.machine := reach_iff.trans (controller_iff h).symm

end Matching.Adversary.Source
