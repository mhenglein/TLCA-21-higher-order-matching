import AdvSourceLanguage

/-! Interleaving regular control with one FIFO bit queue. The regular
language of the control accepts precisely the permitted action logs. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

abbrev Bits := List Bool

def replay : Log → Bits → Option Bits
  | [], q => some q
  | .put b :: w, q => replay w (q ++ [b])
  | .get _ :: _, [] => none
  | .get b :: w, a :: q => if b = a then replay w q else none

def Using (p : Rx) (q v : Bits) := ∃ w, matchesLog p w ∧ replay w q = some v

theorem replay_append (x y : Log) (q : Bits) :
    replay (x ++ y) q = (replay x q).bind (replay y) := by
  induction x generalizing q with
  | nil => rfl
  | cons a x h =>
    cases a with
    | put b => exact h (q ++ [b])
    | get b =>
      cases q with
      | nil => rfl
      | cons c q =>
        by_cases k : b = c <;> simp [replay,k,h]

theorem replay_split (x y : Log) (q v : Bits) :
    replay (x ++ y) q = some v ↔ ∃ u, replay x q = some u ∧ replay y u = some v := by
  rw [replay_append]
  cases replay x q <;> simp

theorem runs_log (M : Machine m) (s) (q) :
    Runs M s q ↔ ∃ w, M.final (drive M s w) = true ∧ replay w q = some [] := by
  constructor
  · intro k
    induction k with
    | stop h => exact ⟨[],h,rfl⟩
    | put b _ h =>
      obtain ⟨w,p,u⟩ := h
      exact ⟨.put b :: w,p,u⟩
    | @get s q b _ h =>
      obtain ⟨w,p,u⟩ := h
      exact ⟨.get b :: w,p,by simp [replay,u]⟩
  · rintro ⟨w,h,k⟩
    induction w generalizing q s with
    | nil =>
      have e : q = [] := Option.some.inj k
      subst q
      exact .stop h
    | cons a w ih =>
      cases a with
      | put b => exact .put b (ih _ _ h k)
      | get b =>
        cases q with
        | nil => cases k
        | cons c q =>
          rw [replay] at k
          split at k
          · next e =>
            subst c
            exact .get (ih _ _ h k)
          · cases k

theorem controller_iff {P : Controller} {p : Rx} (h : Recognizes P p) :
    acceptsQueue P.machine ↔ Using p [] [] := by
  rw [acceptsQueue,runs_log,Using]
  exact exists_congr fun w => and_congr (h w) Iff.rfl

theorem seq_iff {p r : Rx} {q v} :
    Using (.seq p r) q v ↔ ∃ u, Using p q u ∧ Using r u v := by
  constructor
  · rintro ⟨w,⟨x,y,rfl,a,b⟩,h⟩
    obtain ⟨u,c,d⟩ := (replay_split _ _ _ _).mp h
    exact ⟨u,⟨x,a,c⟩,y,b,d⟩
  · rintro ⟨u,⟨x,a,c⟩,y,b,d⟩
    exact ⟨x++y,⟨x,y,rfl,a,b⟩,(replay_split _ _ _ _).mpr ⟨u,c,d⟩⟩

theorem plus_iff {p r : Rx} {q v} :
    Using (.plus p r) q v ↔ Using p q v ∨ Using r q v := by
  constructor
  · rintro ⟨w,a|b,h⟩
    · exact Or.inl ⟨w,a,h⟩
    · exact Or.inr ⟨w,b,h⟩
  · rintro (⟨w,a,h⟩|⟨w,b,h⟩)
    · exact ⟨w,Or.inl a,h⟩
    · exact ⟨w,Or.inr b,h⟩

end Matching.Adversary.Source
