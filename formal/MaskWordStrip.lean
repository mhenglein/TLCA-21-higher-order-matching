import MaskWordSpine

/-! Strip the common prefix of captured unary variables. The two endpoints
coincide in the outer body. They may differ inside a callback. -/
namespace Matching.MaskWord

open Rows CallSource

variable {n m k d : Nat}

def Won (n m : Nat) (hk : 6 ≤ k) :=
  ∃ Y : Fin 6 → Word n, Gives (grid M hk (env n m)) (T n) Y ∧
    ∀ t, H n t (Y (num t)) = demand t

theorem gate {hk : 6 ≤ k} (p : Gives (grid M hk (env n m)) O wanted) : Won n m hk := by
  let w := grid M hk (env n m)
  let R (v : Fin 6 → B) := v = wanted → Won n m hk
  have vars : ∀ {c} {y}, w.given c y → Spine w R c y := by
    rintro _ _ ⟨i,rfl⟩
    cases i with
    | vz =>
      intro Y e _ t
      refine ⟨Y,e,fun r => ?_⟩
      have h : H n (tag (num r)) (Y (num r)) = demand (tag (num r)) := congrFun t (num r)
      rwa [tag_num] at h
    | vs i =>
      cases i with
      | vz =>
        apply spine_word (n := m)
        intro x y _ _ e
        have h : feed (G m .gate) (x (num .gate)) (y (num .gate)) = a := congrFun e (num .gate)
        rw [act] at h
        exact (ba h).elim
      | vs j => cases j
  have z : R wanted := close (w := w) (R := R) p vars
    (fun e => (ag (congrFun e (num .clean))).elim) (fun e => (ba (congrFun e (num .gate))).elim)
    (fun y e => (no_mark _ (congrFun e (num .gate))).elim)
  exact z rfl

structure Sample (n d : Nat) where
  r : Fin d → Row
  x : Fin d → Vec n
  z : Fin d → B

variable {s : Sample n d} {fit : d ≤ k} {b : Fin d → B}

inductive Local (s : Sample n d) (m : Nat) (b : Fin d → B) :
    (A : Ty) → (Fin d → M.Value A) → Prop
  | left : Local s m b (T n ⇒ O) (fun i => H n (s.r i))
  | right : Local s m b (T m) (fun i => G m (s.r i))
  | arg (j : Fin n) : Local s m b D (fun i => s.x i j)
  | outer : Local s m b O s.z
  | inner : Local s m b O b

def layer (s : Sample n d) (m : Nat) (fit : d ≤ k) (b : Fin d → B) : World M.Base k :=
  ⟨d,fit,Local s m b⟩

inductive Tail (s : Sample n d) (m : Nat) (fit : d ≤ k) (b : Fin d → B) :
    (Fin d → B) → Prop
  | left (Y : Fin d → Word n) : Tail s m fit b (fun i => H n (s.r i) (Y i))
  | right (u : Fin d → Vec m) (v : Fin d → B)
      (args : ∀ j, Gives (layer s m fit b) D (fun i => u i j))
      (last : Gives (layer s m fit b) O v) :
      Tail s m fit b (fun i => run (s.r i) (u i) (List.finRange m) (v i))
  | outer : Tail s m fit b s.z
  | inner : Tail s m fit b b
  | leaf : Tail s m fit b (fun _ => a)
  | fail : Tail s m fit b (fun _ => blank)
  | mark (v : Fin d → B) : Tail s m fit b (fun i => F (v i))

theorem strip {v : Fin d → B} (p : Gives (layer s m fit b) O v) :
    ∃ l : Tape n, ∃ y, Tail s m fit b y ∧ ∀ i, v i = play (s.x i) l (y i) := by
  let R (x : Fin d → B) := ∃ l : Tape n, ∃ y, Tail s m fit b y ∧ ∀ i, x i = play (s.x i) l (y i)
  have now {x} (u : Tail s m fit b x) : R x := ⟨[],_,u,fun _ => rfl⟩
  have vars : ∀ {c} {y}, Local s m b c y → Spine (layer s m fit b) R c y := by
    intro c y h
    cases h with
    | left => exact fun Y _ _ => now (.left Y)
    | right =>
      apply spine_word (n := m)
      intro u z hu hz
      simp only [act]
      exact now (.right u z hu hz)
    | arg j =>
      intro x _ t
      obtain ⟨l,y,g,e⟩ := show R x from t
      exact ⟨j :: l,y,g,fun i => congrArg (s.x i j) (e i)⟩
    | outer => exact now .outer
    | inner => exact now .inner
  exact close (R := R) p (fun q => vars q) (now .leaf) (now .fail) (fun y => now (.mark y))

end Matching.MaskWord
