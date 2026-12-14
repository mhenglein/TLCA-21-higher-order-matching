import CallbackSpend

namespace Matching.Callback

abbrev Stage (m n : Nat) (Γ : Ctx) := Bool → Row m → Vector n → Env Γ

inductive Slot (i m n : Nat) : (a : Ty) → Scene m n (Point a) → Prop
  | outside (a : Ty) (s : Spine) : Slot i m n a (fun c _ _ => up a c (plain s))
  | inside (p : Fin n) : Slot i m n (O i) (fun _ _ x => x p)
  | index (p : Fin m) : Slot i m n (K i) (fun _ r _ => r p)

def Staged (i : Nat) (e : Stage m n Γ) :=
  ∀ {a} (j : Var Γ a), Slot i m n a (fun c r x => e c r x j)

inductive Tip (i m n : Nat) : (a : Ty) → Scene m n (Point a) → Prop
  | start {a : Ty} {F : Scene m n (Point a)} (p : Slot i m n a F) : Tip i m n a F
  | tagged (a : Ty) (F : Scene m n Cell) (lit : ∀ r x, (F true r x).1.lit = true) :
      Tip i m n a (fun c r x => up a c (F c r x))
  | finish {T : Scene m n Cell} (w : Track i T) : Tip i m n (O i) T

variable {m n i : Nat} {Γ : Ctx} {a b : Ty} {e : Stage m n Γ}
  {F : Scene m n (Point a)} {T : Scene m n Cell}

theorem Slot.later (v : Slot i m n a F) :
    Slot i m (n+1) a (fun c r x => F c r (fun t => x t.succ)) := by
  cases v with
  | outside => exact .outside _ _
  | inside p => exact .inside p.succ
  | index p => exact .index p

theorem Staged.enter (v : Staged i e) : Staged i (fun c r (x : Vector (n+1)) =>
    extendBy (a := O i) (x 0) (e c r (fun t => x t.succ))) := by
  intro _ j
  cases j with
  | vz => exact .inside 0
  | vs j => exact (v j).later

theorem Tip.result (v : Tip i m n (O i) T) : Track i T := by
  cases v with
  | start p =>
    cases p with
    | outside _ s => exact .leaf [] (plain s) (fun _ _ => rfl)
    | inside p => exact .localAt [] p (fun _ _ => rfl)
  | tagged _ _ l => exact Track.applied l
  | finish w => exact w

theorem Tip.rigid (x : Scene m n Cell) (u : Scene m n (Point a)) :
    Tip i m n b (fun c r w => ap (up (a ⇒ b) c (x c r w)) (u c r w)) :=
  .tagged b (fun c r w => attach c a (x c r w) (down a (u c r w))) (fun _ _ => rfl)

end Matching.Callback
