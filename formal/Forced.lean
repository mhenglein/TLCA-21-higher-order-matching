import Spines

namespace Matching.Counting
open Examples

def unary (i : Nat) (c : Code) := Code.app A (.con i) c
def binary (i : Nat) (c d : Code) := Code.app A (.app A (.con i) c) d
def tree (i : Nat) : Nat → Code
  | 0 => .con 0
  | n+1 => binary i (unary 3 (tree i n)) (unary 4 (tree i n))

def sample (i : Nat) : Obj H := fun k n =>
  binary i (k (rigid D 3) n) (k (rigid D 4) n)

def env (i : Nat) : (j : Nat) → Assignment Tree (stack j)
  | 0 => extend (sample i) reflectVars
  | j+1 => extend (rigid D 3) (env i j)

theorem env_main (i j : Nat) : env i j (mainVar j) = sample i := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem env_old (i j : Nat) (y : Var (stack j) D) : env i j y = rigid D 3 := by
  induction j with
  | zero =>
    cases y with
    | vs y => cases y
  | succ j ih =>
    cases y with
    | vz => rfl
    | vs y => exact ih y

variable {j : Nat}

theorem main_read {Γ : Ctx} (i : Nat) (e : Assignment Tree Γ) (x : Var Γ H)
    (h : e x = sample i) (u : Tm Γ R) :
    read e (.app (.var x) u) = binary i
      (eval rigid e u (rigid D 3) 0) (eval rigid e u (rigid D 4) 0) := by
  exact congrFun (congrFun h (eval rigid e u)) 0

theorem other_read {Γ : Ctx} (i : Nat) (e : Assignment Tree Γ) (x : Var Γ D)
    (h : e x = rigid D i) (u : Tm Γ A) :
    read e (.app (.var x) u) = unary i (read e u) := by
  exact congrFun (congrFun h (eval rigid e u)) 0

/-- The two sibling probes force the newest binder, even when older
    binders of the very same type are available. -/
theorem newest {u : Tm (stack (j+1)) A} {c : Code} (l : Long u)
    (p : read (env 1 (j+1)) u = unary 3 c)
    (q : read (extend (rigid D 4) (env 1 j)) u = unary 4 c) :
    ∃ v : Tm (stack (j+1)) A, Long v ∧ u = .app (.var .vz) v := by
  rcases split_long l with ⟨a,i,h⟩ | ⟨v,_,rfl⟩ | ⟨y,v,k,rfl⟩
  · have same := (const_root h (env 1 (j+1))).trans
      (const_root h (extend (rigid D 4) (env 1 j))).symm
    have r : Code.con 3 = Code.con 4 :=
      (congrArg root p).symm.trans (same.trans (congrArg root q))
    cases r
  · rw [main_read 1 _ _ (env_main 1 _) v] at p
    cases p
  · cases y with
    | vz => exact ⟨v,k,rfl⟩
    | vs y =>
      have e : extend (rigid D 4) (env 1 j) (.vs y) = rigid D 3 := env_old 1 _ y
      have z := other_read 3 _ _ e v
      have r := z.symm.trans q
      cases r

def chain : (n j : Nat) → Tm (stack j) A
  | 0, _ => .con 0
  | n+1, j => .app (.var (mainVar j))
      (.lam (.app (.var .vz) (chain n (j+1))))

theorem chain_long (n j : Nat) : Long (chain n j) := by
  induction n generalizing j with
  | zero => exact .base (.con _)
  | succ n ih => exact .base (.app (.var _) (.lam (.base (.app (.var _) (ih _)))))

theorem force (n j : Nat) (u : Tm (stack j) A) (l : Long u)
    (h : read (env 1 j) u = tree 1 n) (k : read (env 2 j) u = tree 2 n) :
    u = chain n j := by
  induction n generalizing j with
  | zero =>
    rcases split_long l with ⟨_,_,p⟩ | ⟨v,_,rfl⟩ | ⟨y,v,_,rfl⟩
    · exact const_only p h
    · rw [main_read 1 _ _ (env_main 1 _) v] at h; cases h
    · rw [other_read 3 _ _ (env_old 1 _ y) v] at h; cases h
  | succ n ih =>
    rcases split_long l with ⟨_,_,p⟩ | ⟨v,z,rfl⟩ | ⟨y,v,_,rfl⟩
    · have eq := (const_root p (env 1 j)).trans (const_root p (env 2 j)).symm
      rw [h,k] at eq
      change Code.con 1 = Code.con 2 at eq
      cases eq
    · cases z with
      | lam z =>
        rename_i w
        rw [main_read 1 _ _ (env_main 1 _),tree] at h
        rw [main_read 2 _ _ (env_main 2 _),tree] at k
        have p : read (env 1 (j+1)) w = unary 3 (tree 1 n) :=
          (Code.app.inj (Code.app.inj h).2.1).2.2
        have q : read (extend (rigid D 4) (env 1 j)) w = unary 4 (tree 1 n) :=
          (Code.app.inj h).2.2
        have r : read (env 2 (j+1)) w = unary 3 (tree 2 n) :=
          (Code.app.inj (Code.app.inj k).2.1).2.2
        obtain ⟨v,lv,rfl⟩ := newest z p q
        have p' : read (env 1 (j+1)) v = tree 1 n := (Code.app.inj p).2.2
        have r' : read (env 2 (j+1)) v = tree 2 n := (Code.app.inj r).2.2
        rw [ih _ _ lv p' r']
        rfl
    · rw [other_read 3 _ _ (env_old 1 _ y) v] at h; cases h

end Matching.Counting
