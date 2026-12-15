import QFBounds

/-! # Unknown occurrences, before any reduction

Each factor mentions X once. There are 34 structural rows, three
aggregate word rows, four data colours and four colours per state.
-/

namespace Matching.Adversary.Five

abbrev Mask (Γ : Ctx) := ∀ {a}, Var Γ a → Nat

def hide {Γ : Ctx} (p : Mask Γ) {a : Ty} : Mask (a :: Γ)
  | _, .vz => 0
  | _, .vs i => p i

def occurrences : {Γ : Ctx} → {a : Ty} → Mask Γ → Tm Γ a → Nat
  | _, _, p, .var i => p i
  | _, _, _, .con _ => 0
  | _, _, p, .app f x => occurrences p f + occurrences p x
  | _, _, p, .lam t => occurrences (hide p) t

def mentions {Γ : Ctx} {a : Ty} (t : Tm Γ a) := occurrences (fun _ => 1) t

variable {Γ Δ : Ctx} {a : Ty} {m : Nat} (M : Queue.Machine m)

theorem renamed_occ (t : Tm Γ a) (ρ : Ren Γ Δ) (p : Mask Δ)
    (h : ∀ {b} (i : Var Γ b), p (ρ i) = 0) : occurrences p (ren ρ t) = 0 := by
  induction t generalizing Δ with
  | var i => exact h i
  | con => rfl
  | app _ _ l r => rw [ren,occurrences,l _ _ h,r _ _ h]
  | lam _ ih =>
    apply ih (rlift ρ) (hide p)
    intro _ i
    cases i with
    | vz => rfl
    | vs i => exact h i

theorem template_occ (t : Template a) (p : Mask Γ) :
    occurrences (hide (hide p)) (specialize (Γ := Γ) t).term = 0 := by
  exact renamed_occ t.term nilRen (hide (a := Gnd) (hide (a := Un) p)) (fun j => nomatch j)

theorem feed_occ (p : Mask Γ) (r : Row m) (l : Alphabet M) (x : Piece (InRow Γ) (unknown l)) :
    occurrences (hide (hide p)) (feed M r l x).term =
      occurrences (hide (hide p)) x.term := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [feed,ih]
    change _ + occurrences _ (specialize (Γ := Γ) (template M r z)).term = _
    rw [template_occ,Nat.add_zero]
    rfl

theorem one_per_row (r : Row m) : mentions (row M r).term = 1 := by
  let p : Mask (Only M) := fun _ => 1
  change occurrences (hide (hide p)) (specialize (Γ := Only M) (startCode M r)).term +
    occurrences (hide (hide p)) (feed M r (ports M) (hole M)).term = 1
  rw [template_occ,feed_occ]
  rfl

theorem count_factors (l : List (Row m)) :
    mentions (combine (l.map (fun r => (row M r).term))) = l.length := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    change 0 + mentions (row M r).term +
      mentions (combine (l.map (fun q => (row M q).term))) = l.length + 1
    rw [one_per_row,ih,Nat.zero_add,Nat.add_comm]

theorem length_states (m : Nat) : (states m).length = 4*m := by
  have len (l : List (Fin m)) : (l.flatMap statesAt).length = 4*l.length := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      exact Nat.add_comm _ _
  rw [states,len,List.length_finRange]

theorem length_rows (m : Nat) : (rows m).length = 41 + 4*m := by
  have fixed : basics.length = 34 := by decide
  simp only [rows,List.length_append,List.length_map,fixed,exams,length_states,
    dataTests,List.length_cons,List.length_nil]
  omega

theorem unknown_occurrences : mentions (equation M).lhs = 41 + 4*m :=
  (count_factors M (rows m)).trans (length_rows m)

theorem length_ports : (ports M).length =
    16*m + 4*((List.finRange m).filter M.final).length := by
  have moves (l : List (State m)) : (l.flatMap (edges M)).length = 4*l.length := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      exact Nat.add_comm _ _
  have ends (l : List (Fin m)) :
      ((l.flatMap statesAt).flatMap (stops M)).length = 4*(l.filter M.final).length := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.flatMap_cons,List.flatMap_append,List.length_append,ih]
      cases h : M.final q <;> simp [statesAt,stops,h] <;> omega
  rw [ports,List.length_append,moves,length_states,states,ends]
  omega

end Matching.Adversary.Five
