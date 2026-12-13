import Ask

/-! Tests and the values allowed to supply their arguments are defined
    together by induction on simple type. No realizability oracle. -/
namespace Matching.Demand
open Visibility
variable {F : Frame} {a b : Ty} {Γ : Ctx}

def check (F : Frame) (a b : Ty) (test : Path F a → Bool) (f : F.Value (a ⇒ b))
    (x : F.Value a) (p : Path F b) :=
  match see F b (f x) p with
  | none => true
  | some c => attempt F a b test f x p c

theorem check_iff (test : Path F a → Bool) (f : F.Value (a ⇒ b))
    (x : F.Value a) (p : Path F b) : check F a b test f x p = true ↔
      ∀ c, see F b (f x) p = some c → Covers F a b test f x p c := by
  unfold check
  split
  · next h => exact ⟨fun _ _ e => (nomatch h.symm.trans e),fun _ => rfl⟩
  · next h =>
    rw [attempt_iff]
    exact ⟨fun k _ e => Option.some.inj (h.symm.trans e) ▸ k,fun k => k _ h⟩

/-- A valid negative value allows a bounded set of tests on each individual
    argument, even when the remaining arguments are arbitrary tables. -/
def access (F : Frame) : (a : Ty) → (F.Value a → Bool) × (Path F a → Bool)
  | .atom _ => (fun _ => true,fun _ => true)
  | a ⇒ b =>
    let A := access F a
    let B := access F b
    (fun f => (F.table a).rows.all (fun x => B.1 (f x) &&
       (paths F b).rows.all (check F a b A.2 f x)),
     fun p => A.1 p.1 && B.2 p.2)

def Valid (F : Frame) (a : Ty) (x : F.Value a) := (access F a).1 x = true
def Test (F : Frame) (a : Ty) (p : Path F a) := (access F a).2 p = true

theorem arrow {f : F.Value (a ⇒ b)} : Valid F (a ⇒ b) f ↔
    ∀ x : F.Value a, Valid F b (f x) ∧
      ∀ p c, see F b (f x) p = some c → Covers F a b (access F a).2 f x p c := by
  unfold Valid
  rw [access]
  simp only [every,Bool.and_eq_true,check_iff]

theorem pair (x : F.Value a) (p : Path F b) :
    Test F (a ⇒ b) (x,p) ↔ Valid F a x ∧ Test F b p := by
  unfold Test Valid
  rw [access]
  simp only [Bool.and_eq_true]

def Ready (F : Frame) (e : Assignment F.Base Γ) :=
  ∀ {a} (i : Var Γ a), Valid F a (e i)

theorem ready {e : Assignment F.Base Γ} (h : Ready F e)
    {x : F.Value a} (p : Valid F a x) : Ready F (extend x e) := by
  intro b i
  cases i with
  | vz => exact p
  | vs i => exact h i

end Matching.Demand
