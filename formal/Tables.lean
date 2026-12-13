import FiniteModel

/-! Constructive finite enumeration, including equality at function types.
No assumption that every table is lambda-definable. -/
namespace Matching

structure Table (X : Type) where
  rows : List X
  covers : ∀ x, x ∈ rows
  eq : X → X → Bool
  correct : ∀ x y, eq x y = true ↔ x = y

namespace Table
variable {X Y : Type}

def ofList [DecidableEq X] (l : List X) (h : ∀ x, x ∈ l) : Table X :=
  ⟨l,h,fun x y => decide (x=y),fun _ _ => by rw [decide_eq_true_eq]⟩

def image (A : Table X) (f : X → Y) (g : Y → X)
    (fg : ∀ y, f (g y) = y) : Table Y where
  rows := A.rows.map f
  covers y := List.mem_map.mpr ⟨g y,A.covers _,fg y⟩
  eq u v := A.eq (g u) (g v)
  correct u v := by
    rw [A.correct]
    exact ⟨fun h => (fg u).symm.trans ((congrArg f h).trans (fg v)),congrArg g⟩

def product (A : Table X) (B : Table Y) : Table (X × Y) where
  rows := A.rows.flatMap fun x => B.rows.map fun y => (x,y)
  covers p := List.mem_flatMap.mpr ⟨p.1,A.covers _,List.mem_map.mpr ⟨p.2,B.covers _,rfl⟩⟩
  eq p q := A.eq p.1 q.1 && B.eq p.2 q.2
  correct p q := by rw [Bool.and_eq_true,A.correct,B.correct]; exact Prod.ext_iff.symm

def fill (A : Table X) (B : Table Y) (d : Y) : List X → List (X → Y)
  | [] => [fun _ => d]
  | x :: xs => (fill A B d xs).flatMap fun f =>
      B.rows.map fun y z => if A.eq z x then y else f z

theorem fill_covers (A : Table X) (B : Table Y) (d : Y) (f : X → Y) (xs : List X) :
    ∃ g ∈ fill A B d xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨fun _ => d,List.mem_cons_self,by simp⟩
  | cons x xs ih =>
    obtain ⟨g,hg,p⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f x,B.covers _,rfl⟩⟩,?_⟩
    intro z hz
    change (if A.eq z x then f x else g z) = f z
    split
    · next e => exact congrArg f ((A.correct _ _).mp e).symm
    · next ne => exact p z ((List.mem_cons.mp hz).resolve_left (fun e => ne ((A.correct _ _).mpr e)))

def fn (A : Table X) (B : Table Y) (d : Y) : Table (X → Y) where
  rows := fill A B d A.rows
  covers f := by
    obtain ⟨g,hg,e⟩ := fill_covers A B d f A.rows
    have : g = f := funext (fun x => e x (A.covers _))
    exact this ▸ hg
  eq f g := A.rows.all fun x => B.eq (f x) (g x)
  correct f g := by
    rw [List.all_eq_true]
    exact ⟨fun h => funext fun x => (B.correct _ _).mp (h x (A.covers x)),
      fun e x _ => (B.correct _ _).mpr (congrFun e x)⟩

end Table
namespace Frame

variable (F : Frame)

def cells : Table F.Cell :=
  Table.ofList (none :: F.pool.attach.map some) (by
    intro x
    cases x with
    | none => exact List.mem_cons_self
    | some y => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,List.mem_attach _ _,rfl⟩))

def table : (a : Ty) → Table (F.Value a)
  | .atom _ => Table.fn (Table.ofList (List.finRange F.limit) List.mem_finRange) F.cells none
  | .arr a b => Table.fn (table a) (table b) (F.interp b 0)

def environments : (Γ : Ctx) → Table (Assignment F.Base Γ)
  | [] =>
    let e : Assignment F.Base [] := fun x => nomatch x
    ⟨[@e],(by intro f; apply List.mem_singleton.mpr; funext _ x; cases x),
      fun _ _ => true,(by intro f g; constructor; intro; funext _ x; cases x; intro; rfl)⟩
  | a :: Γ =>
    ((F.table a).product (environments Γ)).image
      (fun p => extend p.1 p.2) (fun e => (e .vz,fun i => e (.vs i)))
      (by intro e; funext _ x; cases x <;> rfl)

/-- All possible semantic functions of an open term, including functions
    that may have no syntactic representative. -/
def functions (Γ : Ctx) (a : Ty) : Table (Assignment F.Base Γ → F.Value a) :=
  (F.environments Γ).fn (F.table a) (F.interp a 0)

end Frame

def compatible (P : Problem) (e : Assignment (frame P.rhs).Base P.unknowns) :=
  eval (frame P.rhs).interp e P.lhs = (frame P.rhs).denote P.rhs

/-- Finite semantic overapproximation. A false result is a certificate of failure.
    There is no converse here. -/
def possible (P : Problem) : Bool :=
  let F := frame P.rhs
  (F.environments P.unknowns).rows.any fun e =>
    (F.table P.result).eq (eval F.interp e P.lhs) (F.denote P.rhs)

theorem possible_iff {P : Problem} :
    possible P = true ↔ ∃ e, compatible P e := by
  simp only [possible,List.any_eq_true,Table.correct]
  exact ⟨fun ⟨e,_,p⟩ => ⟨e,p⟩,fun ⟨e,p⟩ => ⟨e,Table.covers _ _,p⟩⟩

theorem impossible {P : Problem} (h : possible P = false) : ¬ Solvable P := by
  rintro ⟨σ,e⟩
  have ht : possible P = true := possible_iff.mpr ⟨_,(solves_iff_model _ _).mp e⟩
  rw [h] at ht
  cases ht

end Matching
