import ScanLimitSeed

namespace Matching.Scan.Limit

open HOM.PCP (Input reduce)
open OneWorld (Point Move)
variable {C : Type} {k : Nat} {s : Seed C k} {g : List GT} {a : GT}

/-- Pull a related column back along an allowed reindexing. -/
theorem model_pull (h : OK s) (b : Ty) (x : Point k → V C b) (u : Holds s b x)
    (r : Move k) (m : s.act r = true) : Holds s b (fun j => x (r j)) := by
  cases b with
  | atom => exact h.2.2 r m x u
  | arr => exact fun q w => u (fun j => r (q j)) (h.2.1 r q m w)

/-- Pure terms respect every seed. No condition is placed on the
interpretations of the constants occurring in the tests. -/
theorem model_pure (h : OK s) (c : Constants (Flat C)) (t : GTm g a)
    (u : GroundConversion.Pure t) (e : Point k → Assignment (Flat C) (g.map mono))
    (d : ∀ {b} (x : GV g b), Holds s (mono b) (fun j => e j (name x))) :
    Holds s (mono a) (fun j => eval c (e j) (put t)) := by
  induction t with
  | var x => exact d x
  | a | c => contradiction
  | app f x l r => exact l u.1 e d id h.1 _ (r u.2 e d)
  | lam t ih =>
    intro r m x v
    apply ih u (fun j => extend (x j) (e (r j)))
    intro b i
    cases i with
    | z => exact v
    | s i => exact model_pull h _ _ (d i) r m

theorem model_row {ts : List GT} (c : Constants (Flat C)) (r : HOM.Row ts)
    (v : GTm [] (TypedSpines.arrows ts)) (h : r.Holds v) :
    eval c (extend (eval c (noneEnv C) (put v)) (noneEnv C)) (item r).input =
      eval c (noneEnv C) (item r).goal := by
  have p := (row_forward r v h).semantic c (noneEnv C)
  rw [eval_sub] at p
  have e : (fun {b} (x : Var [mono (TypedSpines.arrows ts)] b) =>
      eval c (noneEnv C) (push (put v) empty x)) =
      @extend _ _ _ (eval c (noneEnv C) (put v)) (noneEnv C) := by
    funext _ i
    cases i with
    | vz => rfl
    | vs i => cases i
  rwa [e] at p

theorem model_sound (p : Input) (h : HOM.PCP.Solution p) : Full (reduce p) := by
  obtain ⟨t,u,w⟩ := (HOM.PCP.reduction_pure_normal p).mp h
  intro C _ k s c ok
  refine ⟨eval c (noneEnv C) (put t),?_,fun r m => model_row c r t (w r m)⟩
  exact model_pure ok c t u.pure (fun _ => noneEnv C) (fun i => nomatch i)

end Matching.Scan.Limit
