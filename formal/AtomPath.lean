import Fourth

/-! The number of changes of result atom on a branch. At a lambda or
    along a function prefix it stays unchanged. Entering an argument
    pays one precisely if its final atom differs from the head's. -/
namespace Matching.AtomPath

def gap (i j : Nat) := if i = j then 0 else 1

theorem triangle (i j k : Nat) : gap i k ≤ gap i j + gap j k := by
  unfold gap
  split <;> split <;> split <;> omega

def changes (i : Nat) : Code → Nat
  | .var _ | .con _ => 0
  | .lam t => changes i t
  | .app a f t => max (changes i f) (gap i a.result + changes a.result t)

def Reads (i n : Nat) (s t : Spine) :=
  ∀ d, changes i (s d) < n → s d = t d

def Rel : (a : Ty) → Nat → Obj a → Obj a → Prop
  | .atom i, n, x, y => Reads i n x y
  | .arr a b, n, f, g => ∀ m ≤ n, ∀ x y,
    Rel a (m - gap b.result a.result) x y → Rel b m (f x) (g y)

variable {a b : Ty} {Γ : Ctx} {m n : Nat} {x y : Obj a}

theorem lower (p : Rel a n x y) (h : m ≤ n) : Rel a m x y := by
  cases a with
  | atom i => exact fun d q => p d (Nat.lt_of_lt_of_le q h)
  | arr a b =>
    rw [Rel] at p ⊢
    exact fun k z => p k (Nat.le_trans z h)

theorem zero (a : Ty) (x y : Obj a) : Rel a 0 x y := by
  induction a with
  | atom i => exact fun d p => False.elim (Nat.not_lt_zero _ p)
  | arr a b _ ih =>
    rw [Rel]
    intro m e u v _
    rw [Nat.eq_zero_of_le_zero e]
    exact ih _ _

theorem view (a : Ty) :
    (∀ n (x y : Obj a), Rel a n x y →
      Reads a.result n ((bridge a).down x) ((bridge a).down y)) ∧
    (∀ n (s t : Spine), Reads a.result n s t →
      Rel a n ((bridge a).up s) ((bridge a).up t)) := by
  induction a with
  | atom i => exact ⟨fun _ _ _ h => h,fun _ _ _ h => h⟩
  | arr a b ha hb =>
    constructor
    · intro n x y p d h
      rw [Rel] at p
      have q := p n (Nat.le_refl _) _ _ (ha.2 _ (fun _ => .var d) _ (fun _ _ => rfl))
      exact congrArg Code.lam (hb.1 _ _ _ q (d+1) h)
    · intro n s t h
      rw [Rel]
      intro m le x y p
      refine hb.2 m (fun d => .app a (s d) ((bridge a).down x d))
        (fun d => .app a (t d) ((bridge a).down y d)) ?_
      intro d l
      dsimp only at l ⊢
      change max (changes b.result (s d))
        (gap b.result a.result + changes a.result ((bridge a).down x d)) < m at l
      have f := h d (by change changes b.result (s d) < n; omega)
      have u := ha.1 _ _ _ p d (by omega)
      rw [f,u]

def Env (i n : Nat) (e f : Assignment Tree Γ) :=
  ∀ {a} (x : Var Γ a), Rel a (n - gap i a.result) (e x) (f x)

theorem move {i : Nat} {e f : Assignment Tree Γ} (h : Env i n e f) (j : Nat) :
    Env j (n - gap i j) e f := by
  intro a x
  apply lower (h x)
  have p := triangle i j a.result
  omega

theorem bind {i : Nat} {e f : Assignment Tree Γ} (h : Env i n e f)
    (p : m ≤ n) (q : Rel a (m - gap i a.result) x y) :
    Env i m (extend x e) (extend y f) := by
  intro b z
  cases z with
  | vz => exact q
  | vs v => exact lower (h v) (Nat.sub_le_sub_right p _)

def cut : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat → Tm Γ a
  | Γ, a, _, 0 => spare Γ a
  | _, _, .var i, _+1 => .var i
  | _, _, .con i, _+1 => .con i
  | _, _, .lam t, n+1 => .lam (cut t (n+1))
  | _, b, .app (a := a) f t, n+1 =>
    .app (cut f (n+1)) (cut t (n+1-gap b.result a.result))

def out (q : Bool) (t : Tm Γ a) (n : Nat) := if q then cut t n else t

theorem fundamental (t : Tm Γ a) (q : Bool) (e f : Assignment Tree Γ)
    (h : Env a.result n e f) (l : n ≤ m) :
    Rel a n (eval rigid e t) (eval rigid f (out q t m)) := by
  induction t generalizing n m with
  | var x =>
    cases m with
    | zero => rw [Nat.eq_zero_of_le_zero l]; exact zero _ _ _
    | succ m =>
      have p := h x
      simp only [gap,ite_eq_left, Nat.sub_zero] at p
      simpa only [out,cut,ite_self,eval] using p
  | @con Γ a i =>
    cases m with
    | zero => rw [Nat.eq_zero_of_le_zero l]; exact zero _ _ _
    | succ m =>
      simp only [out,cut,ite_self,eval]
      exact (view a).2 n (fun _ => .con i) _ (fun _ _ => rfl)
  | @lam a Γ b t ih =>
    cases m with
    | zero => rw [Nat.eq_zero_of_le_zero l]; exact zero _ _ _
    | succ m =>
      have z : out q (.lam t) (m+1) = .lam (out q t (m+1)) := by cases q <;> rfl
      rw [z,Rel]
      intro j le u v p
      exact ih (extend u e) (extend v f) (bind (i := b.result) h le p) (Nat.le_trans le l)
  | @app Γ a b u t hu ht =>
    cases m with
    | zero => rw [Nat.eq_zero_of_le_zero l]; exact zero _ _ _
    | succ m =>
      have z : out q (.app u t) (m+1) = .app (out q u (m+1))
          (out q t (m+1-gap b.result a.result)) := by cases q <;> rfl
      rw [z]
      have p := hu e f h l
      rw [Rel] at p
      exact p n (Nat.le_refl _) _ _ (ht e f (move (i := b.result) h a.result)
        (Nat.sub_le_sub_right l _))

end Matching.AtomPath
