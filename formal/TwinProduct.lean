import TwinTest

/-! Independent replacements at *all* sites. At a live site,
the exponents multiply. A lost ground argument cannot be restored. -/
namespace Matching.Twin

def chain (s : Test) : Script → Unary → Note → Note
  | [], h, x => h x
  | t :: ts, h, x => times h fun p q => site s t p (chain s ts q x)

def lengthAt (s : Test) : Script → Nat
  | [] => 1
  | t :: ts => if keeps s t then power s t * lengthAt s ts else 0

def live (s : Test) : Script → Bool
  | [] => true
  | t :: ts => keeps s t && live s ts

theorem total (s : Test) (ts : Script) (h : Unary) (x : Note) :
    chain s ts h x = pow h (lengthAt s ts) (if live s ts then x else lost) := by
  induction ts generalizing h with
  | nil => rfl
  | cons t ts ih =>
    cases e : keeps s t with
    | false => simp only [chain,read,e,Bool.false_eq_true,ite_false,times,id_pow,lengthAt,live]; rfl
    | true =>
      simp only [chain,read,e,ite_true,lengthAt,live,Bool.true_and,ih]
      exact composition _ _ _ _

theorem size (n : Nat) (x : Note) :
    (pow pushL n x).1.length = x.1.length + n ∧ (pow pushL n x).2 = x.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨congrArg Nat.succ ih.1,ih.2⟩

theorem recover_all {s : Test} {ts : Script}
    (p : lengthAt s ts = 1) (q : live s ts = true) : ∀ t ∈ ts, Pass s t := by
  induction ts with
  | nil => intro _ m; cases m
  | cons t ts ih =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp q
    rw [lengthAt,ite_eq_left a] at p
    obtain ⟨c,d⟩ := counts p
    intro u m
    rcases List.mem_cons.mp m with rfl | h
    · exact ⟨c,a⟩
    · exact ih d b _ h

theorem forced {s : Test} {ts : Script}
    (e : chain s ts pushL goal = pushL goal) : ∀ t ∈ ts, Pass s t := by
  rw [total] at e
  apply recover_all
  · have h := (size (lengthAt s ts) (if live s ts then goal else lost)).1
    rw [e] at h
    cases v : live s ts <;> rw [v] at h <;>
      exact (Nat.zero_add _).symm.trans (Eq.symm h)
  · have h := (size (lengthAt s ts) (if live s ts then goal else lost)).2
    rw [e] at h
    cases v : live s ts
    · rw [v] at h; cases h
    · rfl

theorem all_exact {ts : Script} (e : ∀ s, chain s ts pushL goal = pushL goal) :
    ∀ t ∈ ts, Exact t := fun _ m => decode (fun s => forced (e s) _ m)

end Matching.Twin
