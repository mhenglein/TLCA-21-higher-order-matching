import AdvCompute

/-! A loop tests a computed bit, performs a step as long as it is
true and stops exactly when it is false. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}

def nonempty : Tree → Bool
  | nil => false
  | .node _ _ => true

def classify : Prog := .alt .isNil (.seq .isNode (.pair .erase .erase))

theorem classify_maps (x : Tree) : Maps classify x (truth (nonempty x)) := by
  intro y
  cases x <;> simp [classify,Eval,nonempty,truth]

theorem Builds.nonempty (a : Builds s f) : Bit s (fun i => Run.nonempty (f i)) := by
  obtain ⟨u,b⟩ := a
  exact ⟨u.seq classify,fun i => (b i).seq (classify_maps _)⟩

def loop (p q : Prog) : Prog := .seq (.star (.seq (test p true) q)) (test p false)

theorem loop_eq (p q : Prog) (x y : Tree) :
    Eval (loop p q) x y ↔ Eval (test p false) x y ∨
      ∃ v, Eval (.seq (test p true) q) x v ∧ Eval (loop p q) v y := by
  constructor
  · rintro ⟨z,a,b⟩
    change Path (Eval (.seq (test p true) q)) x z at a
    cases a with
    | stop => exact .inl b
    | next c d => exact .inr ⟨_,c,_,d,b⟩
  · rintro (a|⟨v,c,z,d,b⟩)
    · exact ⟨x,.stop,a⟩
    · exact ⟨z,.next c d,b⟩

theorem Maps.stop (a : Maps p x (truth false)) : Maps (loop p q) x x := by
  intro v
  rw [loop_eq]
  simp [Eval,test_iff a]

theorem Maps.step (a : Maps p x (truth true)) (b : Maps q x y) (c : Maps (loop p q) y z) :
    Maps (loop p q) x z := by
  intro v
  rw [loop_eq]
  unfold Maps at b c
  simp [Eval,test_iff a,b,c]

theorem Builds.loopOn {U : Type} (state : U → Tree) (next : U → U) (run : U → Bool)
    (start finish : I → U)
    (root : Builds s (fun i => state (start i)))
    (testable : Bit state run)
    (movable : Builds (fun u : {u // run u = true} => state u.val)
      (fun u => state (next u.val)))
    (route : ∀ i, Path (fun a b => run a = true ∧ b = next a) (start i) (finish i))
    (done : ∀ i, run (finish i) = false) :
    Builds s (fun i => state (finish i)) := by
  obtain ⟨p,test⟩ := testable
  obtain ⟨q,move⟩ := movable
  have steps : ∀ {u v : U}, Path (fun a b => run a = true ∧ b = next a) u v →
      run v = false → Maps (loop p q) (state u) (state v) := by
    intro u v path
    induction path with
    | stop =>
      intro h
      exact Maps.stop (h ▸ test _)
    | @next u v w a _ k =>
      intro h
      obtain ⟨r,rfl⟩ := a
      have m : Maps p (state u) (truth (run u)) := test u
      rw [r] at m
      exact m.step (move ⟨u,r⟩) (k h)
  exact root.bind ⟨loop p q,fun i => steps (route i) (done i)⟩

end Matching.Adversary.Run
