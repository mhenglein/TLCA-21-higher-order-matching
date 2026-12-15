import Fork

/-! If changing one ground input loses its entire code, a three-row
derivation forces that input to be returned on every pair of arguments.
The third row is arbitrary. Only the first two rows need to be linked. -/
namespace Matching.Fork

open Rows CallDemand CallHead CallCode

abbrev Binary (i : Nat) := Ty.atom i ⇒ Ty.atom i ⇒ Ty.atom i

variable {F : Frame} {K : Sig} {d i n : Nat} {h : 2 ≤ d} {c : Code}
  {f : F.Value (Binary i)} {x y z : F.Base i}

theorem smaller_input (v : Inside F K h (.atom i) x) (w : Inside F K h (.atom i) y)
    (ok : F.read x n = some c) : CallCode.Rel (smaller c) F K h (.atom i) x y := by
  refine ⟨v,w,?_⟩
  intro m z p e
  exact (Nat.ne_of_lt p.2 (uniform v m n z c e ok)).elim

theorem two_choices (fit : 3 ≤ d) (p : Inside F K h (Binary i) f)
    {x' y' : F.Base i}
    (l : CallCode.Rel (smaller c) F K h (.atom i) x x')
    (r : CallCode.Rel (smaller c) F K h (.atom i) y y')
    (ok : F.read (f x y) n = some c) (miss : F.read (f x' y') n ≠ some c)
    (a b : F.Base i) (j : Nat) :
    (F.read (f a b) j = F.read a j ∧ F.read x n = some c ∧ F.read x' n ≠ some c) ∨
    (F.read (f a b) j = F.read b j ∧ F.read y n = some c ∧ F.read y' n ≠ some c) := by
  let q : Fin 3 → Query F (Binary i) := triple (x,y,n) (x',y',n) (a,b,j)
  have link : Linked (smaller c) F K h (Binary i) (q 0) (q 1) :=
    CallHead.cons l (CallHead.cons r (by intro _ _ _ e; cases e))
  have s : CallHead.Spine F K fit (Binary i) q (.atom i)
      (fun k => CallHead.ground F (Binary i) f (q k)) := by
    rcases classify link (open_table p fit q) id (l := fit) (fun g => g) rfl with u |
        ⟨v,w,e₀,e₁,g⟩
    · exact u
    change f x y = F.clip v at e₀
    change f x' y' = F.clip w at e₁
    rw [e₀] at ok
    rw [e₁] at miss
    obtain ⟨lt,eq,m⟩ := (F.clipped _ _ _).mp ok
    exact (miss ((F.clipped _ _ _).mpr ⟨lt,g _ _ c.held eq,m⟩)).elim
  obtain ⟨t,k,_,u,sl,eq,_⟩ := follow s h
  cases k with
  | first =>
    have e (l : Fin 3) (m : Nat) := eq l m
    have same (l : Fin 3) (m : Nat) : u l m = m := sl l m
    have w (l : Fin 3) (m : Nat) := (same l m) ▸ e l m
    exact .inl ⟨(w 2 j).symm,(w 0 n).trans ok,fun r => miss ((w 1 n).symm.trans r)⟩
  | next k =>
    cases k with
    | first =>
      have e (l : Fin 3) (m : Nat) := eq l m
      have same (l : Fin 3) (m : Nat) : u l m = m := sl l m
      have w (l : Fin 3) (m : Nat) := (same l m) ▸ e l m
      exact .inr ⟨(w 2 j).symm,(w 0 n).trans ok,fun r => miss ((w 1 n).symm.trans r)⟩
    | next k => cases k

theorem read_ext {x y : Base F} (eq : ∀ j, F.read x j = F.read y j) : x = y := by
  funext j
  have z := eq j.val
  simp only [Frame.read,dite_eq_left j.isLt] at z
  cases e : x j <;> cases w : y j <;> rw [e,w] at z <;> simp at z ⊢
  exact Subtype.ext z

theorem projection (fit : 3 ≤ d) (p : Inside F K h (Binary i) f)
    (v : Inside F K h (.atom i) x) (w : Inside F K h (.atom i) y)
    (u : Inside F K h (.atom i) z)
    (hit : F.read x n = some c) (ok : F.read (f x x) n = some c)
    (miss : F.read (f y z) n ≠ some c) : f = (fun u _ => u) ∨ f = (fun _ v => v) := by
  by_cases mid : F.read (f x z) n = some c
  · left
    funext a b
    apply read_ext
    intro j
    rcases two_choices fit p (smaller_input v w hit) (CallCode.self _ u) mid miss a b j with q | q
    · exact q.1
    · exact (q.2.2 q.2.1).elim
  · right
    funext a b
    apply read_ext
    intro j
    rcases two_choices fit p (CallCode.self _ v) (smaller_input v u hit) ok mid a b j with q | q
    · exact (q.2.2 q.2.1).elim
    · exact q.1

end Matching.Fork
