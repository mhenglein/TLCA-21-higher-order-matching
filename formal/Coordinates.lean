import Observe

namespace Matching.Ground

open Visibility
variable {F : Frame} {a : Ty} {Γ : Ctx}

def Depends (n : Nat) (R : Tape F → Tape F → Prop) :=
  ∃ S : List Nat, S.length ≤ n ∧ ∀ v w, Same S v w → R v w

theorem collect {X : Type} (l : List X) (r : X → Tape F → Tape F → Prop) (n : Nat)
    (h : ∀ i ∈ l, Depends n (r i)) :
    Depends (l.length * n) (fun v w => ∀ i ∈ l, r i v w) := by
  induction l with
  | nil => exact ⟨[],Nat.zero_le _,by simp⟩
  | cons i l ih =>
    obtain ⟨S,d,p⟩ := h i List.mem_cons_self
    obtain ⟨T,e,q⟩ := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    refine ⟨S ++ T,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ n]
      exact Nat.add_le_add d e
    · intro v w m j k
      rcases List.mem_cons.mp k with rfl | u
      · exact p v w (fun a b => m a (List.mem_append_left _ b))
      · exact q v w (fun a b => m a (List.mem_append_right _ b)) j u

def capacity (F : Frame) : Ty → Nat
  | .atom _ => F.limit * peak (F.pool.map heads)
  | .arr a b => (F.table a).rows.length * capacity F b

theorem one_slot {f : Tape F → F.Base 0}
    (h : Limited (F := F) (fun v => F.read (f v))) (i : Fin F.limit) :
    Depends (peak (F.pool.map heads)) (fun v w => f v i = f w i) := by
  by_cases p : ∃ x c, F.read (f x) i.val = some c
  · obtain ⟨x,c,e⟩ := p
    obtain ⟨S,l,q⟩ := h _ _ _ e
    have m : c ∈ F.pool := by
      rw [read_eq] at e
      obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp e
      exact d.property
    refine ⟨S,Nat.le_trans l (le_peak (List.mem_map.mpr ⟨_,m,rfl⟩)),?_⟩
    intro v w g
    have z := q v w g
    dsimp only at z
    rw [read_eq,read_eq] at z
    cases e₁ : f v i <;> cases e₂ : f w i <;> simp_all only
      [Option.map_none,Option.map_some,reduceCtorEq,Option.some.injEq,Subtype.ext_iff]
  · have never (v : Tape F) : f v i = none := by
      cases e : f v i with
      | none => rfl
      | some y => exact False.elim (p ⟨v,y.val,by rw [read_eq,e]; rfl⟩)
    exact ⟨[],Nat.zero_le _,fun v w _ => (never v).trans (never w).symm⟩

theorem bounded {f : Family F a} (h : Tame F a f) (self : ∀ v, Eqv F a (f v) (f v)) :
    Depends (capacity F a) (fun v w => Eqv F a (f v) (f w)) := by
  induction a with
  | atom i =>
    obtain ⟨S,d,p⟩ := collect (F := F) (List.finRange F.limit)
      (fun i x y => f x i = f y i) _ (fun i _ => one_slot (f := f) h i)
    refine ⟨S,by simpa only [List.length_finRange,capacity] using d,?_⟩
    intro v w g
    exact funext fun j => p v w g j (List.mem_finRange _)
  | arr a b _ ih =>
    rw [Tame] at h
    let p := fun u (v w : Tape F) => Eqv F a u u → Eqv F b (f v u) (f w u)
    have each (u : F.Value a) : Depends (capacity F b) (p u) := by
      by_cases hu : Eqv F a u u
      · have t := h _ (fixed_left hu)
        have ex (x : Tape F) : Eqv F b (f x u) (f x u) := by
          have q := self x
          rw [Eqv] at q
          exact q.2.2 _ _ hu
        obtain ⟨S,d,q⟩ := ih t ex
        exact ⟨S,d,fun v w g _ => q v w g⟩
      · exact ⟨[],Nat.zero_le _,fun _ _ _ q => False.elim (hu q)⟩
    obtain ⟨S,d,q⟩ := collect (F.table a).rows p _ (fun i _ => each i)
    refine ⟨S,d,?_⟩
    intro v w m
    rw [Eqv]
    refine ⟨fixed_left (self v),fixed_left (self w),?_⟩
    intro u u' e
    have k := self w
    rw [Eqv] at k
    exact compose (q v w m u (Table.covers _ _) (compose e (symmetric e))) (k.2.2 _ _ e)

end Matching.Ground
