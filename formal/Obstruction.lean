import Fourth

/-! A single fixed target. Even at order two, independent function
    coordinates cannot be compressed the way ground coordinates were. -/
namespace Matching.Obstruction

open Examples Ground

def target : Tm [] A := .con 1
abbrev obs := frame target
abbrev unary := A ⇒ A

def ctx : Nat → Ctx
  | 0 => []
  | n+1 => unary :: ctx n

def spine : (n : Nat) → Tm (ctx n) A
  | 0 => .con 1
  | n+1 => .app (.var .vz) (ren shift (spine n))

theorem spine_long (n : Nat) : Long (spine n) ∧ Uses [(A,1)] (spine n) := by
  induction n with
  | zero => exact ⟨.base (.con 1),Or.inl List.mem_cons_self⟩
  | succ n ih =>
    obtain ⟨g,_,p,_⟩ := ren_shape _ (shift (a := unary)) ih.2
    exact ⟨.base (.app (.var .vz) (p ih.1)),trivial,g⟩

def gate (mode : Option Nat) (n : Nat) : Tm [] unary :=
  if mode = some n then .lam (.con 0) else ident A []

def inputs (mode : Option Nat) : (n : Nat) → Assignment obs.Base (ctx n)
  | 0 => fun i => nomatch i
  | n+1 => extend (obs.denote (gate mode n)) (inputs mode n)

theorem realizable (p : Option Nat) (n : Nat) : Aligned obs (inputs p n) (inputs p n) := by
  induction n with
  | zero => intro _ i; cases i
  | succ n ih =>
    have e := itself obs (gate p n) obs.env obs.env (by intro _ i; cases i)
    intro a i
    cases i with
    | vz => exact e
    | vs i => exact ih i

theorem len (n : Nat) : (ctx n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ctx,List.length_cons,ih]

theorem apart (k n : Nat) {a : Ty} (i : Var (ctx n) a) (h : i.level ≠ k) :
    inputs none n i = inputs (some k) n i := by
  induction n with
  | zero => cases i
  | succ n ih =>
    cases i with
    | vz =>
      have ne : k ≠ n := by change (ctx n).length ≠ k at h; rw [len] at h; exact Ne.symm h
      change obs.denote (gate none n) = obs.denote (gate (some k) n)
      simp [gate,ne]
    | vs i => exact ih i h

def value (p : Option Nat) (n : Nat) := eval obs.interp (inputs p n) (spine n)

theorem step (p : Option Nat) (n : Nat) :
    value p (n+1) = if p = some n then obs.interp A 0 else value p n := by
  unfold value
  rw [spine,eval]
  have aux : eval obs.interp (inputs p (n+1)) (ren shift (spine n)) = value p n :=
    eval_ren obs.interp (spine n) (shift (a := unary)) (inputs p (n+1))
  rw [aux]
  change obs.denote (gate p n) (eval obs.interp (inputs p n) (spine n)) = _
  unfold gate
  split <;> rfl

theorem intact (n : Nat) : value none n = obs.denote target := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step,ite_eq_right (by simp),ih]

theorem erased (k n : Nat) (l : k < n) : value (some k) n = obs.interp A 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step]
    split
    · rfl
    · next h =>
      have ne : k ≠ n := fun q => h (congrArg some q)
      exact ih (by omega)

theorem matters (k n : Nat) (l : k < n) : value none n ≠ value (some k) n := by
  rw [intact,erased k n l]
  intro h
  have q : Conv (.con 0) target := (separates _ _).mp h.symm
  have z := Conv.same_nf q
  change Code.con 0 = Code.con 1 at z
  cases z

/-- A list of levels determining the result for all legal assignments has
    length at least n even though the target and its model are fixed. -/
theorem necessary (n : Nat) (S : List Nat)
    (h : ∀ e f : Assignment obs.Base (ctx n), Aligned obs e e → Aligned obs f f →
      (∀ {a} (i : Var (ctx n) a), i.level ∈ S → e i = f i) →
      eval obs.interp e (spine n) = eval obs.interp f (spine n)) :
    n ≤ S.length := by
  have sublist : List.range n ⊆ S := by
    intro k m
    by_cases l : k ∈ S
    · exact l
    · exact False.elim (matters k n (List.mem_range.mp m)
        (h _ _ (realizable none n) (realizable (some k) n)
          (fun i u => apart k n i (fun q => l (q ▸ u)))))
  exact (List.length_range (n := n)) ▸ List.nodup_range.length_le_of_subset sublist

end Matching.Obstruction
