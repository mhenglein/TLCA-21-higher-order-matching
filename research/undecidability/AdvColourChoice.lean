import AdvColourOrder

/-! Tests capable of being aggregated by composition. A body that
passes them acts as one fixed input on all single-colour assignments. -/
namespace Matching.Adversary.Colours

open Trim
open Powers (fixes)

variable {n : Nat}

def plain (u : Pattern n) : Profile n := fun i => singleM (u i)

def split (c : Hue) (x : Fin n → Bool) : Profile n :=
  fun i => if x i then singleM c else others c

def Same (u v : Pattern n) (c : Hue) := ∀ i, u i = c ↔ v i = c

theorem covers (u v : Pattern n) (c : Hue) (h : Same u v c) :
    below (plain v) (split c (fun i => decide (u i = c))) := by
  intro i j p
  have r : v i = j := of_decide_eq_true p
  subst j
  unfold split
  split
  · next k =>
    have a := (h i).mp (of_decide_eq_true k)
    simp [singleM,a]
  · next k =>
    have a : c ≠ v i := fun e => k (decide_eq_true ((h i).mpr e.symm))
    simp [others,singleM,a]

structure Checked (t : Tm (Scope n) P) : Prop where
  ordinary : ∀ u, fixes (dia (value t (plain u)))
  agrees : ∀ c, fixes (arm (value t (plain (fun _ => c))) (singleM c))
  grouped : ∀ c u, Conv (exclusive (value t (split c u)) c) one

def Picks (t : Tm (Scope n) P) (j : Fin n) :=
  ∀ u : Pattern n, selects (value t (plain u)) (u j)

theorem unanimous {t : Tm (Scope n) P} (p : Checked t) {f : Pattern n → Hue}
    (k : ∀ u, selects (value t (plain u)) (f u)) (c : Hue) : f (fun _ => c) = c := by
  by_cases e : f (fun _ => c) = c
  · exact e
  · have a := second (k (fun _ => c)) (singleM c)
    have h : singleM c (f (fun _ => c)) = false := by simp [singleM,Ne.symm e]
    rw [h] at a
    cases (a.symm.trans (p.agrees c).2).same_nf

theorem independent {t : Tm (Scope n) P} (p : Checked t) {f : Pattern n → Hue}
    (k : ∀ u, selects (value t (plain u)) (f u))
    (u v : Pattern n) (c : Hue) (r : f u = c) (h : Same u v c) : f v = c := by
  apply Classical.byContradiction
  intro e
  let s := fun i => decide (u i = c)
  have a := second (k u) (singleM c)
  have b := second (k v) (others c)
  have x : singleM c (f u) = true := by simp [singleM,r]
  have y : others c (f v) = true := by simp [others,singleM,Ne.symm e]
  rw [x] at a
  rw [y] at b
  rcases excludes _ _ (p.grouped c s) with w|w
  · exact no_drop _ _ (covers u u c (fun _ => Iff.rfl)) a w
  · exact no_drop _ _ (covers u v c h) b w

/-- The selected position works for all patterns and, in each returned
operation, all triples of positive Church numerals. -/
theorem choose_input (t : Tm (Scope n) P) (p : Checked t) : ∃ j, Picks t j := by
  have g (u : Pattern n) := (dia_fixes _).mp (p.ordinary u)
  let f (u) := Classical.choose (g u)
  have k (u) : selects (value t (plain u)) (f u) := Classical.choose_spec (g u)
  have l : Law f := ⟨unanimous p k,independent p k⟩
  obtain ⟨j,h⟩ := position l
  exact ⟨j,fun u => by rw [← h u]; exact k u⟩

def slot : {n : Nat} → Fin n → Var (Scope n) P
  | n+1, i => Fin.cases .vz (fun j => .vs (slot (n := n) j)) i

theorem slot_read (i : Fin n) (x : Profile n) :
    value (.var (slot i)) x = code (x i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i (fun j => x j.succ)

theorem works (i : Fin n) : Checked (.var (slot i)) := by
  constructor
  · intro u
    rw [slot_read,dia_fixes]
    exact ⟨_,singleton (u i)⟩
  · intro c
    rw [slot_read]
    have k := second (singleton c) (singleM c)
    rw [show singleM c c = true by simp [singleM]] at k
    exact ⟨(first _ _).trans (unit _),k⟩
  · intro c u
    rw [slot_read]
    apply valid_mask
    unfold split
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

end Matching.Adversary.Colours
