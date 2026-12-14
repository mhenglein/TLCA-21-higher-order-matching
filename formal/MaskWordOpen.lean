import MaskWordRows

/-! A lambda premise for all inputs to a curried word at once. -/
namespace Matching.MaskWord

open Rows

variable {k n : Nat} {w : World M.Base k}

abbrev Gives (w : World M.Base k) (A : Ty) (x : Fin w.n → M.Value A) :=
  Der K M.interp k w A x true

theorem given_long {A : Ty} {v : Fin w.n → M.Value A} (h : w.given A v) :
    Gives w A v :=
  (reflect_reify K M.interp k A).2 _ _ ((reflect_reify K M.interp k A).1 _ _ (.var h))

theorem use_word {f : Fin w.n → Word n} (p : Gives w (T n) f)
    (x : Fin w.n → Vec n) {y : Fin w.n → B}
    (u : ∀ j, Gives w D (fun i => x i j)) (v : Gives w O y) :
    Gives w O (fun i => feed (f i) (x i) (y i)) := by
  induction n with
  | zero => exact application (a := O) (c := O) p v
  | succ n ih =>
    exact ih (application (a := D) (c := T n) p (u 0))
      (fun i j => x i j.succ) (fun j => u j.succ)

theorem abstract_word {f : Fin w.n → Word n}
    (all : ∀ (z : World M.Base k) (r : Fin z.n → Fin w.n), Maps w z r →
      ∀ (x : Fin z.n → Vec n) (y : Fin z.n → B),
      (∀ j, z.given D (fun i => x i j)) → z.given O y →
      Gives z O (fun i => feed (f (r i)) (x i) (y i))) :
    Gives w (T n) f := by
  induction n generalizing w with
  | zero =>
    apply Der.lam
    intro m hm r y
    exact all (w.add hm r y) r (fun h => Extra.old h) (fun _ => Fin.elim0) y
      (fun j => Fin.elim0 j) Extra.fresh
  | succ n ih =>
    apply Der.lam
    intro m hm r a
    apply ih
    intro z s h x y u v
    apply all z (fun i => r (s i)) (fun e => h (Extra.old e)) (fun i => push (a (s i)) (x i)) y _ v
    intro j
    cases j using Fin.cases with
    | zero => exact h Extra.fresh
    | succ j => exact u j

theorem padded_id (w : World M.Base k) : Gives w D (fun _ => id) :=
  .lam (fun _ _ _ => .base (.var Extra.fresh))

end Matching.MaskWord
