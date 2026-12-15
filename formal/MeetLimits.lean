import MeetConjunction

/-! Two sharp limits. A second application of a rigid head admits a
nonrectangular positive test. At the original target, mixtures of
identity and a constant may require every position under renamings. -/
namespace Matching.Meet

open Star

abbrev groundTy := Ty.atom 0
def mark : Tm [] (U 0) := .con 2
def point : Tm [] groundTy := .con 1
def deeper (r : Bool → Bool) :=
  Conv (.app (.app (if r false then twice 0 else once 0)
    (.app (if r true then twice 0 else once 0) mark)) point) (.app mark (.app mark point))

theorem not_deeper : ¬ Box deeper := by
  intro p
  have e : deeper (fun _ => false) :=
    p _ (fun i => i) (fun i => !i) (by intro i; cases i <;> simp)
      (conv_iff.mpr rfl) (conv_iff.mpr rfl)
  have n := (conv_iff.mp e)
  change goalCode = Code.app groundTy (.con 2) goalCode at n
  cases n

def overwrite (b : Bool) : Tm [] (U 0) :=
  if b then .lam (.app (.con 2) (.con 1 : Tm [groundTy] groundTy)) else .lam (.var .vz)

variable {I : Type}

def word (r : I → Bool) : List I → Tm [] groundTy
  | [] => point
  | i :: l => .app (overwrite (r i)) (word r l)

theorem any_true (r : I → Bool) (l : List I) :
    Conv (word r l) sample.rhs ↔ ∃ i ∈ l, r i = true := by
  induction l with
  | nil =>
    constructor
    · intro g
      have w := conv_iff.mp g
      change Code.con 1 = goalCode at w
      cases w
    · rintro ⟨_,k,_⟩; cases k
  | cons i l ih =>
    cases e : r i with
    | false =>
      simp only [word,overwrite,e,Bool.false_eq_true,ite_false]
      have v : Conv (.app (.lam (.var .vz)) (word r l)) sample.rhs ↔
          Conv (word r l) sample.rhs := by
        erw [conv_iff,conv_iff]
        rfl
      erw [v,ih]
      simp [e]
    | true =>
      simp only [word,overwrite,e,ite_true]
      exact ⟨fun _ => ⟨i,List.mem_cons_self,e⟩,fun _ => conv_iff.mpr rfl⟩

theorem overwrite_not_box : ¬ Box (fun r : Bool → Bool => Conv (word r [false,true]) sample.rhs) := by
  intro p
  have e := p (fun _ => false) (fun i => i) (fun i => !i) (by intro i; cases i <;> simp)
    (conv_iff.mpr rfl) (conv_iff.mpr rfl)
  obtain ⟨_,_,q⟩ := (any_true _ _).mp e
  cases q

theorem cannot_drop (l : List I) (f : I → I)
    (s : ∀ r, Conv (word r l) sample.rhs → Conv (word (fun i => r (f i)) l) sample.rhs) :
    ∀ i ∈ l, ∃ j ∈ l, f j = i := by
  classical
  intro i m
  let r := fun j => decide (j = i)
  obtain ⟨j,u,p⟩ := (any_true _ _).mp (s r ((any_true _ _).mpr ⟨i,m,decide_eq_true rfl⟩))
  exact ⟨j,u,of_decide_eq_true p⟩

end Matching.Meet
