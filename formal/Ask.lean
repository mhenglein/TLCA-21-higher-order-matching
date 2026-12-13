import Whole

/-! Finite observations. A path supplies actual semantic arguments through
    to a ground slot. All argument tables are allowed in a raw path. -/
namespace Matching.Demand
open Visibility

def Path (F : Frame) : Ty → Type
  | .atom _ => Fin F.limit
  | a ⇒ b => F.Value a × Path F b

def paths (F : Frame) : (a : Ty) → Table (Path F a)
  | .atom _ => Table.ofList (X := Fin F.limit) (List.finRange F.limit) List.mem_finRange
  | a ⇒ b => (F.table a).product (paths F b)

variable {F : Frame} {a b : Ty} {c : Code} {Γ : Ctx} {n : Nat}

def see (F : Frame) : (a : Ty) → F.Value a → Path F a → Option Code
  | .atom _, x, p => F.read x p.val
  | _ ⇒ b, f, (u,p) => see F b (f u) p

def size : Option Code → Nat
  | none => 0
  | some t => heads t

def costs {X : Type} (f : X → Option Code) (l : List X) := (l.map (fun x => size (f x))).sum

def Hits {X : Type} (f : X → Option Code) (l : List X) := ∀ x ∈ l, ∃ d, f x = some d

def Same {X : Type} (f g : X → Option Code) (l : List X) := ∀ x ∈ l, g x = f x

theorem positive (c : Code) : 1 ≤ heads c := by
  induction c with
  | var | con => exact Nat.le_refl _
  | lam _ ih => exact ih
  | app _ _ _ ih _ => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem length_le {X : Type} {f : X → Option Code} {l : List X} (h : Hits f l) :
    l.length ≤ costs f l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨c,hc⟩ := h x List.mem_cons_self
    have w := positive c
    have t := ih (fun y m => h _ (List.mem_cons_of_mem _ m))
    simp only [costs,List.map_cons,List.sum_cons,hc,size,List.length_cons] at t ⊢
    omega

def lists {X : Type} (D : Table X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => [] :: D.rows.flatMap (fun x => (lists D n).map (x :: ·))

theorem covers {X : Type} (D : Table X) (l : List X) (d : l.length ≤ n) :
    l ∈ lists D n := by
  induction n generalizing l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero d)]
    exact List.mem_cons_self
  | succ n ih =>
    cases l with
    | nil => exact List.mem_cons_self
    | cons x xs =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x,D.covers _,List.mem_map.mpr ⟨xs,ih xs (Nat.le_of_succ_le_succ d),rfl⟩⟩)

theorem every {X : Type} (D : Table X) (f : X → Bool) :
    D.rows.all f = true ↔ ∀ x, f x = true := by
  rw [List.all_eq_true]
  exact ⟨fun h x => h x (D.covers _),fun h x _ => h x⟩

/-- A support list is chosen before changing the argument. It has to work
    for every replacement agreeing with all of its observations. -/
def Covers (F : Frame) (a b : Ty) (test : Path F a → Bool)
    (f : F.Value (a ⇒ b)) (x : F.Value a) (p : Path F b) (c : Code) :=
  ∃ l : List (Path F a), (∀ s ∈ l, test s = true) ∧ Hits (see F a x) l ∧
    costs (see F a x) l ≤ heads c ∧
    ∀ y, Same (see F a x) (see F a y) l → see F b (f y) p = some c

def attempt (F : Frame) (a b : Ty) (test : Path F a → Bool)
    (f : F.Value (a ⇒ b)) (x : F.Value a) (p : Path F b) (c : Code) :=
  (lists (paths F a) (heads c)).any fun l =>
    (l.all test && l.all (fun s => (see F a x s).isSome)) &&
    (decide (costs (see F a x) l ≤ heads c) &&
      (F.table a).rows.all fun y =>
        !(l.all (fun s => decide (see F a y s = see F a x s))) ||
          decide (see F b (f y) p = some c))

theorem attempt_iff (test : Path F a → Bool) (f : F.Value (a ⇒ b)) (x : F.Value a)
    (p : Path F b) (c : Code) :
    attempt F a b test f x p c = true ↔ Covers F a b test f x p c := by
  simp only [attempt,Covers,Hits,Same,List.any_eq_true,Bool.and_eq_true,
    List.all_eq_true,Option.isSome_iff_exists,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq]
  constructor
  · rintro ⟨l,_,⟨e,h⟩,d,k⟩
    exact ⟨l,e,h,d,fun y r => (k y (Table.covers _ _)).resolve_left (fun w => w r)⟩
  · rintro ⟨l,e,h,d,k⟩
    exact ⟨l,covers _ _ (Nat.le_trans (length_le h) d),⟨e,h⟩,d,fun y _ => Classical.or_iff_not_imp_left.mpr
      (fun z => k y (Classical.byContradiction z))⟩

end Matching.Demand
