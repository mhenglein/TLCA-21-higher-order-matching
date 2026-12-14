import AdvSelectors
import CellDecision

/-! A finite list of open interpolation tests on one common body.
Each row can have its own rigid context. Close that context under
lambdas before packing rows, so the witness cannot use the test names. -/
namespace Matching.Adversary

open Interpolation (domains close feed feed_sub)

variable {Γ Δ Θ : Ctx} {a b : Ty} {i : Nat}

structure Row (Γ : Ctx) (i : Nat) where
  {ctx : Ctx}
  give : Sub Γ ctx
  goal : Tm ctx (O i)

def Row.pass (q : Row Γ i) (t : Tm Γ (O i)) :=
  Conv (sub q.give t) q.goal

def HasBody (qs : List (Row Γ i)) :=
  ∃ t, ∀ q ∈ qs, q.pass t

def leafRows (qs : List (Row Γ i)) :=
  qs.all (fun q => Cellular.terminal (nf q.goal))

def wrap : (Δ : Ctx) → {Γ : Ctx} → {a : Ty} → Tm (Δ ++ Γ) a → Tm Γ (domains Δ a)
  | [], _, _, t => t
  | _ :: Δ, _, _, t => wrap Δ (.lam t)

def under : (Δ : Ctx) → Sub Γ Θ → Sub (Δ ++ Γ) (Δ ++ Θ)
  | [], σ => σ
  | _ :: Δ, σ => slift (under Δ σ)

theorem wrap_sub (σ : Sub Γ Θ) (t : Tm (Δ ++ Γ) a) :
    sub σ (wrap Δ t) = wrap Δ (sub (under Δ σ) t) := by
  induction Δ generalizing a with
  | nil => rfl
  | cons b Δ ih => exact ih (.lam t)

def left : {Δ : Ctx} → (Γ : Ctx) → Ren Δ (Δ ++ Γ)
  | _ :: _, _, _, .vz => .vz
  | _ :: _, Γ, _, .vs x => .vs (left Γ x)

def right : (Δ : Ctx) → Ren Γ (Δ ++ Γ)
  | [], _, x => x
  | _ :: Δ, _, x => .vs (right Δ x)

theorem under_left (σ : Sub Γ Θ) (x : Var Δ a) :
    under Δ σ (left Γ x) = .var (left Θ x) := by
  induction x with
  | vz => rfl
  | vs x ih => rw [left,under,slift,ih]; rfl

theorem under_right (Δ : Ctx) (σ : Sub Γ Θ) (x : Var Γ a) :
    under Δ σ (right Δ x) = ren (right Δ) (σ x) := by
  induction Δ with
  | nil => exact (ren_id _).symm
  | cons b Δ ih => rw [right,under,slift,ih,ren_ren]; rfl

def wrapEmpty (Δ : Ctx) (t : Tm Δ a) : Tm [] (domains Δ a) := wrap Δ (ren (left []) t)

theorem wrapEmpty_close (t : Tm Δ a) : wrapEmpty Δ t = close t := by
  induction Δ generalizing a with
  | nil =>
    have h : @left [] [] = (fun _ x => x) := by funext _ x; cases x
    simp only [wrapEmpty,wrap,close,h,ren_id]
    rfl
  | cons b Δ ih =>
    erw [close,← ih]
    simp only [wrapEmpty,wrap,ren]
    have h : @left (b :: Δ) [] = @rlift Δ (Δ ++ []) b (left []) := by
      funext _ x; cases x <;> rfl
    rw [h]

theorem close_eq {s t : Tm Δ a} : Conv (close s) (close t) ↔ Conv s t := by
  induction Δ generalizing a with
  | nil => exact Iff.rfl
  | cons b Δ ih =>
    erw [close,close,ih,conv_iff,Cellular.nf_lam,Cellular.nf_lam,Code.lam.injEq,conv_iff]

theorem close_leaf (t : Tm Δ a) :
    Cellular.terminal (nf (close t)) = Cellular.terminal (nf t) := by
  induction Δ generalizing a with
  | nil => rfl
  | cons b Δ ih => erw [close,ih,Cellular.nf_lam,Cellular.terminal]

theorem feed_close_open (t : Tm Γ a) (σ : Sub Γ Δ) :
    Conv (feed σ (sub empty (close t))) (sub σ t) := by
  induction Γ generalizing a with
  | nil =>
    rw [empty_unique σ empty]
    exact .refl _
  | cons b Γ ih =>
    let τ : Sub Γ Δ := fun x => σ (.vs x)
    have p := Conv.app (ih (.lam t) τ) (Conv.refl (σ .vz))
    refine p.trans ((Conv.beta (sub (slift τ) t) _).trans ?_)
    rw [sub_sub]
    have eq : (fun {c} (x : Var (b :: Γ) c) =>
        sub (single (σ .vz)) (slift τ x)) = @σ := by
      funext _ x
      cases x with
      | vz => rfl
      | vs x => rw [slift,sub_ren]; exact sub_id _
    rw [eq]
    exact .refl _

abbrev X (Γ : Ctx) (i : Nat) := domains Γ (O i)

def Row.probe (q : Row Γ i) : Tm [X Γ i] (domains q.ctx (O i)) :=
  wrap q.ctx (feed (fun x => ren (left [X Γ i]) (q.give x)) (.var (right q.ctx .vz)))

def openX (x : Tm [] (X Γ i)) : Tm Γ (O i) := feed vars (sub empty x)

theorem probe_sub (q : Row Γ i) (σ : Sub [X Γ i] []) :
    sub σ q.probe = close (sub q.give (openX (σ .vz))) := by
  rw [Row.probe,wrap_sub,feed_sub,sub,under_right,← wrapEmpty_close]
  unfold wrapEmpty openX
  have w : (fun {a} (x : Var Γ a) =>
      sub (under q.ctx σ) (ren (left [X Γ i]) (q.give x))) =
      (fun {a} (x : Var Γ a) => ren (left []) (q.give x)) := by
    funext _ x
    rw [sub_ren]
    have e : (fun {a} (j : Var q.ctx a) =>
        under q.ctx σ (left [X Γ i] j)) = @Live.asSub _ _ (left []) := by
      funext _ j; exact under_left σ j
    rw [e,Live.as_ren]
  rw [w,feed_sub,sub_sub,empty_unique (fun x => sub q.give (empty x)) empty]
  have f (t : Tm q.ctx (O i)) : ren (left []) t = sub (Live.asSub (left [])) t :=
    (Live.as_ren _ _).symm
  rw [f,feed_sub,sub_sub]
  have g : (fun {a} (j : Var Γ a) => sub (Live.asSub (left [])) (sub q.give (vars j))) =
      (fun {a} (j : Var Γ a) => ren (left []) (q.give j)) := by
    funext _ j; simp only [vars,sub,Live.as_ren]
  rw [g,empty_unique (fun x => sub (Live.asSub (left [])) (empty x)) (Live.asSub (right q.ctx)),
    Live.as_ren]

def consTest (t : Tm Γ a) (u : Tm Γ (O i)) : Tm Γ (O i) :=
  .app (.app (.con 1) t) u

theorem cons_code (t : Tm Γ a) (u : Tm Γ (O i)) :
    nf (consTest t u) = .app (O i) (.app a (.con 1) (nf t)) (nf u) := rfl

theorem cons_eq {t t' : Tm Γ a} {u u' : Tm Γ (O i)} :
    Conv (consTest t u) (consTest t' u') ↔ Conv t t' ∧ Conv u u' := by
  simp [conv_iff,cons_code]

def lhs : List (Row Γ i) → Tm [X Γ i] (O i)
  | [] => .con 0
  | q :: qs => consTest q.probe (lhs qs)

def rhs : List (Row Γ i) → Tm [] (O i)
  | [] => .con 0
  | q :: qs => consTest (close q.goal) (rhs qs)

def problem (qs : List (Row Γ i)) : Problem :=
  ⟨[X Γ i], O i, lhs qs, rhs qs⟩

theorem packTests (qs : List (Row Γ i)) (σ : Sub [X Γ i] []) :
    Conv (sub σ (lhs qs)) (rhs qs) ↔ ∀ q ∈ qs, q.pass (openX (σ .vz)) := by
  induction qs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => .refl _⟩
  | cons q qs ih =>
    change Conv (consTest (sub σ q.probe) (sub σ (lhs qs)))
      (consTest (close q.goal) (rhs qs)) ↔ _
    rw [cons_eq,probe_sub,close_eq,ih]
    simp [Row.pass]

theorem packed (qs : List (Row Γ i)) : Solvable (problem qs) ↔ HasBody qs := by
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨_,(packTests qs σ).mp h⟩
  · rintro ⟨t,h⟩
    refine ⟨push (close t) empty,(packTests qs _).mpr ?_⟩
    intro q m
    have e : Conv (openX (close t)) t := by
      have p := feed_close_open t (Δ := Γ) vars
      rw [sub_id] at p
      exact p
    exact (e.subst q.give).trans (h q m)

theorem shells (qs : List (Row Γ i)) (l : leafRows qs = true) :
    Cellular.shells (problem qs) = true := by
  change Cellular.fits 1 (nf (lhs qs)) (nf (rhs qs)) true = true
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (show
      (Cellular.terminal (nf q.goal) && leafRows qs) = true from l)
    have c := Cellular.all_leaves 1 (nf q.probe) (nf (close q.goal)) ((close_leaf _).trans a)
    rw [lhs,rhs,cons_code,cons_code]
    simp only [Cellular.fits,Cellular.terminal,decide_true,Bool.false_and,
      Bool.true_and,Bool.false_or,Bool.and_true,c,ih b]

def decideLeaves (qs : List (Row Γ i)) := Cellular.solve (problem qs)

theorem leaves_iff (qs : List (Row Γ i)) (l : leafRows qs = true) :
    decideLeaves qs = true ↔ HasBody qs :=
  (Cellular.solve_iff (shells qs l)).trans (packed qs)

end Matching.Adversary
