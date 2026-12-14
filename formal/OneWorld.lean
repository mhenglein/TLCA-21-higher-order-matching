import RowTransfer

/-!
One finite set of positions with allowed reindexings. A proposed
relation at each atom is lifted by recursion on types. Valid proposals
give one-object systems of bounded arity. There is no requirement that
a related column be denoted by a term.
-/
namespace Matching.OneWorld

variable {k : Nat} {F : Frame} {P : Problem} {a : Ty}

abbrev Point (k : Nat) := Fin (k+1)
abbrev Move (k : Nat) := Point k → Point k
abbrev Tape (F : Frame) (k : Nat) := Point k → F.Base 0
abbrev Ground (F : Frame) (k : Nat) := Nat → Tape F k → Bool

def points (k : Nat) : Table (Point k) :=
  Table.ofList (List.finRange _) List.mem_finRange

def moves (k : Nat) : Table (Move k) :=
  (points k).fn (points k) 0

def bits : Table Bool :=
  Table.ofList [false,true] (by intro b; cases b <;> simp)

def columns (F : Frame) (k : Nat) (a : Ty) : Table (Point k → F.Value a) :=
  (points k).fn (F.table a) (F.interp a 0)

structure Seed (F : Frame) (k : Nat) where
  act : Move k → Bool
  ground : Ground F k

variable (S : Seed F k)

def atoms (P : Problem) : List Nat := (P.palette.map Ty.result).eraseDups

def accepts (P : Problem) (i : Nat) (x : Tape F k) : Bool :=
  if i ∈ atoms P then S.ground i x else true

def holds (P : Problem) : (a : Ty) → (Point k → F.Value a) → Bool
  | .atom i, x => accepts S P i x
  | .arr a b, f => (moves k).rows.all fun r =>
    !(S.act r) || (columns F k a).rows.all fun x =>
      !(holds P a x) || holds P b (fun j => f (r j) (x j))

def monoid : Bool :=
  S.act id && (moves k).rows.all fun r =>
    !(S.act r) || (moves k).rows.all fun u =>
      !(S.act u) || S.act (fun j => r (u j))

def fixed (P : Problem) (i : Nat) : Bool :=
  accepts S P i (fun _ => F.interp (.atom i) 0) &&
  (moves k).rows.all fun r =>
    !(S.act r) || (columns F k (.atom i)).rows.all fun x =>
      !(accepts S P i x) || accepts S P i (fun j => x (r j))

def valid (P : Problem) : Bool :=
  monoid S && ((atoms P).all (fixed S P) &&
    P.alphabet.all fun g => holds S P g.1 (fun _ => F.interp g.1 g.2))

theorem all {X : Type} (A : Table X) (f : X → Bool) :
    A.rows.all f = true ↔ ∀ x, f x = true := by
  rw [List.all_eq_true]
  exact ⟨fun p x => p x (A.covers x),fun p x _ => p x⟩

theorem imp (b c : Bool) : (!b || c) = true ↔ (b = true → c = true) := by
  cases b <;> simp

variable {S}

theorem rules (ok : valid S P = true) :
    S.act id = true ∧ ∀ r, S.act r = true → ∀ u, S.act u = true →
      S.act (fun j => r (u j)) = true := by
  have m := ((Bool.and_eq_true _ _).mp ok).1
  simpa only [monoid, Bool.and_eq_true, all, imp] using m

theorem base (ok : valid S P = true) (i : Nat) :
    accepts S P i (fun _ => F.interp (.atom i) 0) = true ∧
    ∀ r, S.act r = true → ∀ x, accepts S P i x = true →
      accepts S P i (fun j => x (r j)) = true := by
  by_cases h : i ∈ atoms P
  · have g := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).2).1
    have e := List.all_eq_true.mp g i h
    simp only [fixed, Bool.and_eq_true, all, imp] at e
    exact e
  · simp [accepts,h]

abbrev system (ok : valid S P = true) : Rows.System F.Base (k+1) where
  Obj := Unit
  n := fun _ => k+1
  small := fun _ => Nat.le_refl _
  step := fun _ _ r => S.act r = true
  refl := fun _ => (rules ok).1
  trans := fun {_ _ _ r u} p q => (rules ok).2 r p u q
  ground := fun _ i x => accepts S P i x = true
  pull := fun {_ _ r i x} p q => (base ok i).2 r p x q

theorem lift_iff (ok : valid S P = true) (a : Ty) (v : Point k → F.Value a) :
    holds S P a v = true ↔ Rows.Lift (system ok) a () v := by
  induction a with
  | atom i => rfl
  | arr b c ihb ihc =>
    simp only [holds,all,imp,Rows.Lift]
    exact ⟨fun h _ r hr x hx => (ihc _).mp (h r hr x ((ihb _).mpr hx)),
      fun h r hr x hx => (ihc _).mpr (h () r hr x ((ihb _).mp hx))⟩

theorem respects (ok : valid S P = true) :
    Rows.Respects (system ok) P.alphabet F.interp := by
  intro b i g t
  cases t
  apply (lift_iff ok b _).mp
  rcases g with g | ⟨j,rfl,rfl⟩
  · have e := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).2).2
    exact List.all_eq_true.mp e (b,i) g
  · exact (base ok j).1


def assign {X : Type} (A : Table X) (d : X) : List Nat → List (Nat → X)
  | [] => [fun _ => d]
  | i :: l => (assign A d l).flatMap fun f =>
    A.rows.map fun v j => if j = i then v else f j

theorem assign_cover {X : Type} (A : Table X) (d : X) (f : Nat → X) (l : List Nat) :
    (fun j => if j ∈ l then f j else d) ∈ assign A d l := by
  induction l with
  | nil => simp [assign]
  | cons i l ih =>
    apply List.mem_flatMap.mpr
    refine ⟨_,ih,List.mem_map.mpr ⟨f i,A.covers _,?_⟩⟩
    funext j
    by_cases h : j = i <;> simp [h]

def seeds (F : Frame) (k : Nat) (P : Problem) : List (Seed F k) :=
  let A := (columns F k (.atom 0)).fn bits true
  ((moves k).fn bits true).rows.flatMap fun r =>
    (assign A (fun _ => true) (atoms P)).map fun g => ⟨r,g⟩

def restrict (P : Problem) (S : Seed F k) : Seed F k :=
  ⟨S.act,fun i => if i ∈ atoms P then S.ground i else fun _ => true⟩

theorem seeds_cover (P : Problem) (S : Seed F k) :
    restrict P S ∈ seeds F k P := by
  apply List.mem_flatMap.mpr
  exact ⟨_,Table.covers _ S.act,List.mem_map.mpr ⟨_,
    assign_cover _ _ S.ground (atoms P),rfl⟩⟩

def admits (P : Problem) (S : Seed F k) : (Γ : Ctx) → Assignment F.Base Γ → Bool
  | [], _ => true
  | a :: Γ, e => holds S P a (fun _ => e .vz) && admits P S Γ (fun y => e (.vs y))

theorem admits_iff (ok : valid S P = true) {Γ : Ctx} (e : Assignment F.Base Γ) :
    admits P S Γ e = true ↔
    ∀ {a} (x : Var Γ a) (t : (system ok).Obj), Rows.Lift (system ok) a t (fun _ => e x) := by
  induction Γ with
  | nil =>
    constructor
    · intro _ a x
      cases x
    · intro _
      rfl
  | cons a Γ ih =>
    rw [admits,Bool.and_eq_true,ih,lift_iff ok]
    constructor
    · rintro ⟨h,p⟩ b x t
      cases t
      cases x with
      | vz => exact h
      | vs y => exact p y ()
    · intro h
      exact ⟨h .vz (),fun y => h (.vs y)⟩

def retained (P : Problem) (S : Seed (frame P.rhs) k) : Bool :=
  let F := frame P.rhs
  (F.environments P.unknowns).rows.any fun e =>
    admits P S P.unknowns e &&
      decide (((F.view P.result).down (eval F.interp e P.lhs) 0) = some (nf P.rhs))

theorem retained_iff {S : Seed (frame P.rhs) k} (ok : valid S P = true) :
    retained P S = true ↔ ∃ e : Assignment (frame P.rhs).Base P.unknowns,
      Rows.Reads P e ∧ Rows.Related P (system ok) e := by
  simp only [retained,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,admits_iff ok]
  exact ⟨fun ⟨e,_,r,h⟩ => ⟨e,h,r⟩,fun ⟨e,h,r⟩ => ⟨e,Table.covers _ _,r,h⟩⟩


def refutes (P : Problem) (k : Nat) : Bool :=
  (seeds (frame P.rhs) k P).any fun S => valid S P && !(retained P S)

theorem refutes_iff :
    refutes P k = true ↔ ∃ S : Seed (frame P.rhs) k,
      valid S P = true ∧ retained P S = false := by
  simp only [refutes,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · exact fun ⟨S,_,ok,h⟩ => ⟨S,ok,h⟩
  · rintro ⟨S,ok,h⟩
    have hc : accepts (restrict P S) P = accepts S P := by
      funext i x
      by_cases g : i ∈ atoms P <;> simp [accepts,restrict,g]
    have hl : holds (restrict P S) P = holds S P := by
      funext b v
      induction b with
      | atom => exact congrFun (congrFun hc _) _
      | arr b c hb hq =>
        simp only [holds,hb,hq]
        rfl
    refine ⟨_,seeds_cover P S,?_,?_⟩
    · have hf : fixed (restrict P S) P = fixed S P := by
        funext i
        simp only [fixed,hc]
        rfl
      simp only [valid,hf,hl]
      exact ok
    · have he : ∀ Γ, admits P (restrict P S) Γ = admits P S Γ := by
        intro Γ
        induction Γ with
        | nil => rfl
        | cons a Γ ih =>
          funext e
          simp only [admits,hl,ih]
      simp only [retained,he]
      exact h

theorem excludes_budget (h : refutes P k = true) :
    ¬ ∃ e : Assignment (frame P.rhs).Base P.unknowns,
      Rows.Reads P e ∧ Rows.Retains P (Nat.succ_pos k) e := by
  obtain ⟨_,ok,hn⟩ := refutes_iff.mp h
  refine (Rows.separator _ _ _).mpr ⟨system ok,respects ok,fun g => ?_⟩
  exact Bool.false_ne_true (hn.symm.trans ((retained_iff ok).mpr g))

theorem refutes_sound (h : refutes P k = true) : ¬ Solvable P :=
  Rows.reject_read (excludes_budget h)

def stage (P : Problem) (k : Nat) : Option Bool :=
  if search P (k+1) then some true
  else if refutes P k then some false else none

theorem yes : stage P k = some true ↔ search P (k+1) = true := by
  unfold stage
  split <;> simp_all

theorem no : stage P k = some false ↔ refutes P k = true := by
  unfold stage
  split
  · rename_i h
    simp [show refutes P k ≠ true from fun bad => refutes_sound bad (search_sound h)]
  · simp

theorem verdict {b : Bool} (h : stage P k = some b) :
    b = true ↔ Solvable P := by
  cases b with
  | true => exact iff_of_true rfl (search_sound (yes.mp h))
  | false => exact iff_of_false Bool.false_ne_true (refutes_sound (no.mp h))

theorem stops_iff (P : Problem) :
    (∃ k b, stage P k = some b) ↔ Solvable P ∨ ∃ k, ∃ S : Seed (frame P.rhs) k,
      valid S P = true ∧ retained P S = false := by
  constructor
  · rintro ⟨k,b,h⟩
    cases b with
    | true => exact .inl ((verdict h).mp rfl)
    | false => exact .inr ⟨k,refutes_iff.mp (no.mp h)⟩
  · rintro (s | ⟨k,g⟩)
    · obtain ⟨k,h⟩ := (eventually P).mp s
      exact ⟨k,true,yes.mpr (search_mono h (Nat.le_succ k))⟩
    · exact ⟨k,false,no.mpr (refutes_iff.mpr g)⟩

end Matching.OneWorld
