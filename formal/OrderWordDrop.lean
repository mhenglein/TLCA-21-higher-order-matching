import ForkProjection
import StarUnary

/-! A unary function that transmits a change either is identity
or transmits a change at a strictly lower height. -/
namespace Matching.OrderWord

open Rows CallDemand CallHead Star

def ht : Code → Nat
  | .app _ f t => max (ht f) (ht t) + 1
  | .lam t => ht t + 1
  | _ => 1

theorem subheight {t c : Code} (p : t ∈ c.parts) : t = c ∨ ht t < ht c := by
  induction c with
  | var | con => exact .inl (List.mem_singleton.mp p)
  | lam c ih =>
    rcases List.mem_cons.mp p with e | e
    · exact .inl e
    · right
      rw [ht]
      rcases ih e with rfl | r <;> omega
  | app a f x l r =>
    rcases List.mem_cons.mp p with e | e
    · exact .inl e
    · right
      rw [ht]
      rcases List.mem_append.mp e with u | v
      · rcases l u with rfl | b <;> omega
      · rcases r v with rfl | b <;> omega

variable {F : Frame} {K : Sig} {d i n : Nat} {h : 2 ≤ d} {c : Code}
  {x y : F.Base i} {g : F.Value (U i)} {I : Type}

def pad (i : Nat) : Tm [] (U i ⇒ Fork.Binary i) :=
  .lam (.lam (.lam (.app (.var (.vs (.vs .vz))) (.var (.vs .vz)))))

theorem identity (fit : 3 ≤ d) (p : Inside F K h (U i) g)
    (l : CallCode.Rel (smaller c) F K h (.atom i) x y)
    (ok : F.read (g x) n = some c) (miss : F.read (g y) n ≠ some c) :
    g = (fun a => a) := by
  have z : Inside F K h (U i ⇒ Fork.Binary i) (F.denote (pad i)) :=
    Ceiling.denoted (by exact ⟨trivial,trivial⟩)
  funext a
  apply Fork.read_ext
  intro j
  rcases Fork.two_choices fit (inside_app z p) l (CallCode.self _ l.1) ok miss a a j with u | u
  · exact u.1
  · exact u.1

theorem lower_change (fit : 3 ≤ d) (p : Inside F K h (U i) g)
    (ne : g ≠ (fun a => a)) (vx : Inside F K h (.atom i) x) (vy : Inside F K h (.atom i) y)
    (ok : F.read (g x) n = some c) (miss : F.read (g y) n ≠ some c) :
    ∃ m t, ht t < ht c ∧ F.read x m = some t ∧ F.read y m ≠ some t := by
  apply Classical.byContradiction
  intro no
  apply ne
  refine identity fit p ⟨vx,vy,?_⟩ ok miss
  intro m t u v
  have w := (subheight u.1).resolve_left (by
    intro e
    exact Nat.lt_irrefl _ (e ▸ u.2 : c.parts.length < c.parts.length))
  exact Classical.byContradiction (fun e => no ⟨m,t,w,v,e⟩)

def play (F : Frame) (i : Nat) (f : I → F.Value (U i)) : List I → F.Base i → F.Base i
  | [], z => z
  | j :: l, z => f j (play F i f l z)

noncomputable def cost (F : Frame) (i : Nat) (f : I → F.Value (U i)) (l : List I) :=
  open Classical in (l.filter (fun j => decide (f j ≠ (fun a => a)))).length

variable {f : I → F.Value (U i)}

theorem play_in (ok : ∀ j, Inside F K h (U i) (f j)) (vx : Inside F K h (.atom i) x)
    (l : List I) : Inside F K h (.atom i) (play F i f l x) := by
  induction l with
  | nil => exact vx
  | cons j l ih => exact inside_app (ok j) ih

theorem sensitive (fit : 3 ≤ d) (ok : ∀ j, Inside F K h (U i) (f j))
    (vx : Inside F K h (.atom i) x) (vy : Inside F K h (.atom i) y) {l : List I}
    (hit : F.read (play F i f l x) n = some c)
    (miss : F.read (play F i f l y) n ≠ some c) : cost F i f l < ht c := by
  classical
  induction l generalizing n c with
  | nil => cases c <;> exact Nat.zero_lt_succ _
  | cons j l ih =>
    by_cases a : f j = (fun b => b)
    · simp only [play,a] at hit miss
      have z : cost F i f (j :: l) = cost F i f l := by
        unfold cost
        rw [List.filter_cons]
        rw [ite_eq_right (fun e => (of_decide_eq_true e) a)]
      rw [z]
      exact ih hit miss
    · obtain ⟨m,t,b,u,v⟩ := lower_change fit (ok j) a
        (play_in ok vx l) (play_in ok vy l) hit miss
      have w := ih u v
      have z : cost F i f (j :: l) = cost F i f l + 1 := by simp [cost,a]
      rw [z]
      omega

end Matching.OrderWord
