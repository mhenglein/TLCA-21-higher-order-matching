import AdvReduction

/-! # Orders, ground sorts and constant-free witnesses -/

/-! The three input restrictions use the same syntax traversal.
Binders checks just the annotations in a constant-free term. All
checks the type of every subterm, including redexes. -/
namespace Matching.Adversary.Fragment

variable {Γ Δ : Ctx} {a b : Ty} {P Q : Ty → Prop}

def Binders (P : Ty → Prop) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, _, .var _ => True
  | _, _, .con _ => False
  | _, _, .app f t => Binders P f ∧ Binders P t
  | _, _, @Tm.lam a _ _ t => P a ∧ Binders P t

def All (P : Ty → Prop) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, a, .var _ => P a
  | _, _, .con _ => False
  | _, b, .app f t => P b ∧ All P f ∧ All P t
  | _, _, @Tm.lam a _ b t => P (a ⇒ b) ∧ All P t

theorem result {t : Tm Γ a} (h : All P t) : P a := by
  cases t with
  | var => exact h
  | con => exact False.elim h
  | app | lam => exact h.1

theorem inspect {t : Tm Γ a} (h : Binders P t) (g : ∀ {b}, Var Γ b → Q b)
    (wide : ∀ {b}, P b → Q b) (app : ∀ {b c}, Q (b ⇒ c) → Q c)
    (lam : ∀ {b c}, P b → Q c → Q (b ⇒ c)) : All Q t := by
  induction t with
  | var i => exact g i
  | con => exact False.elim h
  | app f x ih k =>
    have l := ih h.1 g
    exact ⟨app (result l),l,k h.2 g⟩
  | lam _ ih =>
    have l := ih h.2 (by
      intro b i
      cases i with
      | vz => exact wide h.1
      | vs j => exact g j)
    exact ⟨lam h.1 (result l),l⟩

theorem no_symbol {t : Tm Γ a} (h : Binders P t) : symbols t = [] := by
  induction t with
  | var => rfl
  | con => exact False.elim h
  | app _ _ l r => rw [symbols,l h.1,r h.2]; rfl
  | lam _ l => exact l h.2

theorem rename {t : Tm Γ a} (h : Binders P t) (ρ : Ren Γ Δ) : Binders P (ren ρ t) := by
  induction t generalizing Δ with
  | var => trivial
  | con => exact False.elim h
  | app _ _ l r => exact ⟨l h.1 ρ,r h.2 ρ⟩
  | lam _ l => exact ⟨h.1,l h.2 (rlift ρ)⟩

theorem map {t : Tm Γ a} (h : All P t) (f : ∀ {b}, P b → Q b) (ρ : Ren Γ Δ) :
    All Q (ren ρ t) := by
  induction t generalizing Δ with
  | var => exact f h
  | con => exact False.elim h
  | app _ _ l r => exact ⟨f h.1,l h.2.1 ρ,r h.2.2 ρ⟩
  | lam _ l => exact ⟨f h.1,l h.2 (rlift ρ)⟩

theorem weaken {t : Tm Γ a} (h : All P t) (f : ∀ {b}, P b → Q b) : All Q t := by
  simpa only [ren_id] using (map h f (fun i => i))

theorem symbols_nil {t : Tm Γ a} (h : All P t) : symbols t = [] := by
  induction t with
  | var => rfl
  | con => exact False.elim h
  | app _ _ l r => rw [symbols,l h.2.1,r h.2.2]; rfl
  | lam _ l => exact l h.2

end Matching.Adversary.Fragment

/-! A syntax-only certificate for a constant-free term using atoms 0
and 1. In a two-atom context it suffices to check the binder types.
The stronger statement checks the type of every subterm as well. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}


def Two : Ty → Prop
  | .atom i => i ≤ 1
  | .arr a b => Two a ∧ Two b

def Bare (t : Tm Γ a) := Fragment.Binders Two t
def AllTwo (t : Tm Γ a) := Fragment.All Two t

def ContextTwo (Γ : Ctx) := ∀ {a : Ty}, Var Γ a → Two a

theorem two_type {t : Tm Γ a} (h : AllTwo t) : Two a := Fragment.result h

theorem all_two {t : Tm Γ a} (h : Bare t) (g : ContextTwo Γ) : AllTwo t :=
  Fragment.inspect h g (fun p => p) (fun p => p.2) (fun p q => ⟨p,q⟩)

theorem no_symbol {t : Tm Γ a} (h : Bare t) : symbols t = [] := Fragment.no_symbol h

theorem bare_ren {t : Tm Γ a} (h : Bare t) (ρ : Ren Γ Δ) : Bare (ren ρ t) :=
  Fragment.rename h ρ

theorem bare_sub {t : Tm Γ a} (h : Bare t) {σ : Sub Γ Δ}
    (g : ∀ {b} (i : Var Γ b), Bare (σ i)) : Bare (sub σ t) := by
  induction t generalizing Δ with
  | var i => exact g i
  | con => exact False.elim h
  | app _ _ l r => exact ⟨l h.1 g,r h.2 g⟩
  | lam _ l =>
    refine ⟨h.1,l h.2 ?_⟩
    intro b i
    cases i with
    | vz => trivial
    | vs j => exact bare_ren (g j) shift

theorem two_o : Two o := Nat.zero_le _
theorem two_ans : Two Ans := Nat.le_refl _
theorem two_U : Two U := ⟨two_o,two_o⟩
theorem two_C : Two C := ⟨two_U,two_U⟩
theorem two_A : Two A := ⟨two_C,two_C⟩
theorem two_obs : Two Obs := ⟨two_A,two_ans⟩
theorem two_out : Two Out := ⟨two_obs,two_ans⟩

theorem two_box (d) : Two (Box d) := by
  induction d with
  | zero => exact two_C
  | succ _ ih => exact ⟨two_C,ih⟩

theorem two_child (d) : Two (Child (Box d)) := ⟨two_box d,two_box d,two_out⟩
theorem two_step (d) : Two (Step (Box d)) := ⟨two_box d,two_box d,two_child d,two_out⟩
theorem two_halt (d) : Two (Halt (Box d)) := ⟨two_box d,two_out⟩
theorem two_unknown (d) : Two (Unknown d) :=
  ⟨two_box d,two_halt d,two_step d,two_step d,two_step d,two_out⟩

theorem two_target : Two Target := ⟨⟨two_C,two_ans⟩,two_ans⟩
theorem two_bundle (h : Two a) : Two (Bundle a) :=
  ⟨⟨h,two_ans,two_ans⟩,two_ans,two_ans⟩

end Matching.Adversary.Arena.Code

/-! Pure arithmetic, the wrapper and the register constructor. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}


theorem bare_word {f : Tm Γ U} {x : Tm Γ o} (h : Bare f) (k : Bare x) (n) :
    Bare (Powers.word f x n) := by
  induction n with
  | zero => exact k
  | succ _ l => exact ⟨h,l⟩

theorem bare_numeral (n) : Bare (numeral (Γ := Γ) n) :=
  by refine ⟨two_U,two_o,bare_word ?_ ?_ n⟩ <;> exact True.intro

theorem bare_join {v u : Tm Γ C} (p : Bare v) (q : Bare u) : Bare (Powers.join v u) :=
  ⟨⟨⟨two_C,two_C,two_U,True.intro,True.intro,True.intro⟩,p⟩,q⟩

theorem bare_clean : Bare (cleanTm (Γ := Γ)) :=
  ⟨two_C,two_U,two_o,⟨True.intro,two_o,True.intro⟩,⟨True.intro,True.intro⟩,True.intro⟩

theorem bare_watch (n) : Bare (watchTm (Γ := Γ) n) := by
  refine ⟨two_C,two_C,two_U,two_o,bare_word ?_ ?_ n⟩
  · exact ⟨True.intro,two_o,True.intro⟩
  · exact ⟨⟨True.intro,two_o,⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩

theorem bare_pass {v u : Tm Γ C} (p : Bare v) (q : Bare u) : Bare (passTm v u) :=
  ⟨⟨bare_watch 1,p⟩,q⟩

theorem bare_marks {x : Inputs d Γ} {v : Tm Γ C} (p : ∀ i, Bare (x i)) (q : Bare v) :
    Bare (marksTm x v) := by
  induction d with
  | zero => exact q
  | succ _ ih => exact ⟨⟨bare_watch 3,p 0⟩,ih (x := fun i => x i.succ) (fun i => p _)⟩

theorem bare_supply {t : StateTm d Γ} {x : Inputs d Γ} (p : Bare t) (q : ∀ i, Bare (x i)) :
    Bare (supply t x) := by
  induction d with
  | zero => exact p
  | succ _ ih => exact ih (t := .app t (x 0)) (x := fun i => x i.succ) ⟨p,q 0⟩ (fun i => q _)

theorem bare_pack (f : Body d Γ)
    (p : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (x : Inputs d Δ), (∀ i, Bare (x i)) → Bare (f ρ x)) :
    Bare (pack f) := by
  induction d generalizing Γ with
  | zero => exact p _ _ (fun i => Fin.elim0 i)
  | succ k ih =>
    rw [pack]
    refine ⟨two_C,ih _ ?_⟩
    intro Δ ρ x q
    apply p
    intro i
    cases i using Fin.cases with
    | zero => exact True.intro
    | succ j => exact q j

theorem bare_guard {t : StateTm d Γ} (p : Bare t) : Bare (guardTm t) :=
  bare_pack _ (fun ρ _ q => bare_marks q ⟨bare_clean,bare_supply (bare_ren p ρ) q⟩)

theorem bare_token (w : Mode (Fin d)) (i) : Bare (tokenTm (Γ := Γ) w i) := by
  apply bare_guard
  apply bare_pack
  intro Δ ρ x q
  induction List.finRange d with
  | nil => exact bare_numeral 1
  | cons j _ ih =>
    apply bare_join _ ih
    unfold select
    split
    · exact q _
    · exact bare_numeral 1

end Matching.Adversary.Arena.Code

/-! Every recipe used to implement a command constructs bare syntax.
The same holds as the callback binds successively more answers. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

variable {s t : StateTm d Γ} {u : RepliesTm d Γ}

theorem bare_recipe (hs : Bare s) (ht : Bare t) (hu : ∀ i, Bare (u i))
    {x : Tm Γ C} (hx : Bare x) (r : Recipe (Fin d)) :
    Bare (use (syntaxOps s t u) x r) := by
  induction r with
  | seed => exact hx
  | unit => exact bare_numeral 1
  | double => exact bare_numeral 2
  | mul _ _ f g => exact bare_join f g
  | left _ f => exact bare_supply hs f
  | right _ f => exact bare_supply ht f
  | child i _ h => exact ⟨hu i,h⟩

theorem bare_body (hs : Bare s) (ht : Bare t) (hu : ∀ i, Bare (u i))
    (r : Recipe (Fin d)) : Bare (bodyTm s t u r) := by
  refine ⟨two_C,bare_recipe (bare_ren hs shift) (bare_ren ht shift)
    (u := fun i => ren shift (u i)) (fun i => bare_ren (hu i) shift) ?_ r⟩
  exact True.intro

theorem bare_keep {z : Tm Γ C} {v : Tm Γ A} (hz : Bare z) (hv : Bare v) :
    Bare (keepTm z v) := by
  refine ⟨two_C,bare_pass (bare_ren hz shift) ?_⟩
  exact ⟨bare_ren hv shift,True.intro⟩

theorem bare_sample (hs : Bare s) : Bare (sampleTm s) :=
  bare_supply hs (x := fun _ => numeral 1) (fun _ => bare_numeral 1)

theorem bare_done (hs : Bare s) (B : Board (Fin d)) (w : Mode (Fin d)) :
    Bare (doneTm B w s) := by
  apply bare_guard (d := 1)
  apply bare_keep (bare_sample hs)
  apply bare_body hs hs
  exact fun _ => ⟨two_C,True.intro⟩

theorem bare_joinTm (hs : Bare s) (ht : Bare t) (hu : ∀ i, Bare (u i))
    (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act) :
    Bare (joinTm B P w a s t u) := by
  apply bare_guard (d := 1)
  apply bare_keep (bare_sample hs)
  apply bare_keep (bare_sample ht)
  refine bare_keep ?_ (bare_body hs ht hu _)
  exact ⟨hu _,bare_numeral 1⟩

theorem bare_save (hu : ∀ i, Bare (u i)) (i j) : Bare (save u i j) := by
  unfold save put
  split
  · exact True.intro
  · exact bare_ren (hu _) shift

theorem bare_walk {h : Tm Γ (Child (Box d))} {k : Tm Γ Obs}
    (hs : Bare s) (ht : Bare t) (hh : Bare h) (hk : Bare k) (hu : ∀ i, Bare (u i))
    (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act) (l) :
    Bare (walkTm B P w a s t h k l u) := by
  induction l generalizing Γ with
  | nil => exact ⟨hk,bare_joinTm hs ht hu B P w a⟩
  | cons i _ ih =>
    exact ⟨⟨⟨hh,bare_token w i.1⟩,bare_token w i.2⟩,two_A,
      ih (bare_ren hs shift) (bare_ren ht shift) (bare_ren hh shift)
        (bare_ren hk shift) (bare_save hu i)⟩

theorem bare_action (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (g a) :
    Bare (actionTm (Γ := Γ) B P w g a) := by
  unfold actionTm
  refine ⟨two_box _,two_box _,two_child _,two_obs,?_⟩
  apply bare_walk <;> first | exact True.intro | exact fun _ => ⟨two_C,True.intro⟩

theorem bare_halt (B : Board (Fin d)) (w : Mode (Fin d)) :
    Bare (haltTm (Γ := Γ) B w) := by
  refine ⟨two_box _,two_obs,True.intro,?_⟩
  apply bare_done
  exact True.intro

end Matching.Adversary.Arena.Code

/-! The two sides use no rigid constants and all types in the
derivations are over the two designated atoms. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}


theorem bare_cons (p : Two a) : Bare (consOp (Γ := Γ) (a := a)) :=
  ⟨p,two_bundle p,⟨p,two_ans,two_ans⟩,two_ans,⟨True.intro,True.intro⟩,
     ⟨True.intro,True.intro⟩,True.intro⟩

theorem bare_bundle {f : X → Tm Γ a} (p : Two a) (h : ∀ i, Bare (f i)) (l) :
    Bare (bundle f l) := by
  induction l with
  | nil => exact ⟨⟨p,two_ans,two_ans⟩,two_ans,True.intro⟩
  | cons i _ ih => exact ⟨⟨bare_cons p,h i⟩,ih⟩

theorem bare_call (B : Board (Fin d)) (P : Palette (Fin d)) (r : Row (Fin d) 1)
    {x : Tm Γ (Unknown d)} (q : Bare x) : Bare (call B P r x) :=
  ⟨⟨⟨⟨⟨q,bare_token _ _⟩,bare_halt _ _⟩,bare_action _ _ _ _ _⟩,bare_action _ _ _ _ _⟩,
    bare_action _ _ _ _ _⟩

theorem bare_body_test (B : Board (Fin d)) (P : Palette (Fin d)) (i) :
    Bare (testBody B P i) := by
  refine ⟨two_unknown d,⟨two_C,two_ans⟩,?_,two_A,True.intro,True.intro,bare_numeral _⟩
  apply bare_call
  exact True.intro

theorem bare_left (B : Board (Fin d)) (P : Palette (Fin d)) (i) :
    Bare (leftTest B P i) :=
  ⟨bare_sub (bare_body_test B P i) (fun i => nomatch i),True.intro⟩

theorem bare_right (i : Trial (Fin d)) :
    Bare (rightTest i) := ⟨⟨two_C,two_ans⟩,True.intro,bare_numeral _⟩

def PureInput (Q : Problem) :=
  Q.alphabet = [] ∧ ContextTwo Q.unknowns ∧ Two Q.result ∧ AllTwo Q.lhs ∧ AllTwo Q.rhs

theorem singleton_two (d : Nat) : ContextTwo [Unknown d] := by
  intro a i
  cases i with
  | vz => exact two_unknown _
  | vs j => cases j

theorem empty_two : ContextTwo [] := fun i => nomatch i

theorem pure_equation (B : Board (Fin d)) (P : Palette (Fin d)) :
    PureInput (equation B P) := by
  have l := bare_bundle two_target (bare_left B P) (trials B P)
  have r := bare_bundle two_target bare_right (trials B P)
  refine ⟨?_,singleton_two d,two_bundle two_target,all_two l (singleton_two d),all_two r empty_two⟩
  change symbols (bundle (leftTest B P) (trials B P)) ++ symbols (bundle rightTest (trials B P)) = []
  rw [no_symbol l,no_symbol r]
  rfl

theorem pure_input (M : Queue.Machine m) : PureInput (instanceOf M) :=
  pure_equation _ _

end Matching.Adversary.Arena.Code

/-! The unbounded parameter is the palette size. There is one unknown,
of order eight when atoms have order one. The test count is cubic. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

theorem box_order (d) : (Box d).order ≤ 4 := by
  induction d with
  | zero => decide
  | succ d h =>
    change max 4 (Box d).order ≤ 4
    omega

theorem unknown_order (d) : (Unknown d).order = 8 := by
  have h := box_order d
  have k : (Halt (Box d)).order = 6 := by
    change max ((Box d).order + 1) 6 = 6
    omega
  have c : (Child (Box d)).order = 6 := by
    change max ((Box d).order + 1) (Halt (Box d)).order = 6
    rw [k]; omega
  have s : (Step (Box d)).order = 7 := by
    change max ((Box d).order + 1) (max ((Box d).order + 1)
      (max ((Child (Box d)).order + 1) 6)) = 7
    rw [c]; omega
  change max ((Box d).order + 1) (max ((Halt (Box d)).order + 1)
    (max ((Step (Box d)).order + 1) (max ((Step (Box d)).order + 1)
      (max ((Step (Box d)).order + 1) 6)))) = 8
  rw [k,s]
  omega

theorem one_unknown (M : Queue.Machine m) :
    (instanceOf M).unknowns = [Unknown (m+9)] ∧ (Unknown (m+9)).order = 8 ∧
      (instanceOf M).result = Bundle Target ∧ (instanceOf M).result.order = 7 :=
  ⟨rfl,unknown_order _,rfl,rfl⟩

theorem pair_count (P : Palette D) : P.pairs.length = P.all.length * P.all.length := by
  simp only [Palette.pairs,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat]

theorem trial_count (B : Board D) (P : Palette D) :
    (trials B P).length = 1 + (4 + P.all.length * P.all.length) * 2 +
      P.all.length * (1 + P.all.length * P.all.length) := by
  simp only [trials,acceptRows,guardRows,profiles,List.length_cons,List.length_nil,
    List.length_flatMap,List.length_append,List.length_map,pair_count,
    List.map_const',List.sum_replicate_nat]
  rw [Nat.add_comm 1 (P.all.length * P.all.length)]
  omega

end Matching.Adversary.Arena.Code

/-! Positive instances have constant-free solutions over the same
two atoms. Negative instances reject even arbitrary open solutions. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}


theorem bare_program (p : Plan n) (s : Frame Γ (Box d) n) : Bare (program s p) := by
  induction p generalizing Γ with
  | stop => exact ⟨True.intro,True.intro⟩
  | step _ _ _ _ ih =>
    exact ⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,two_box d,two_box d,ih (descend s)⟩

theorem bare_witness (p : Plan 1) (d) : Bare (witness (Box d) p) := by
  have k : Bare (firstCall (Box d) p) :=
    ⟨two_box d,two_box d,two_obs,bare_program p _,True.intro⟩
  exact ⟨two_box d,two_halt d,two_step d,two_step d,two_step d,two_obs,
    ⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,k⟩,True.intro⟩

def PureSolvable (Q : Problem) := ∃ σ : Candidate Q,
  Solves Q σ ∧ ∀ {a} (i : Var Q.unknowns a), AllTwo (σ i) ∧ symbols (σ i) = []

theorem pure_implies {Q : Problem} (h : PureSolvable Q) : Solvable Q :=
  ⟨_,h.choose_spec.1⟩

theorem pure_solution (h : common B) (P : Palette (Fin d)) :
    PureSolvable (equation B P) := by
  obtain ⟨p,q⟩ := h
  refine ⟨push (witness (Box d) p) empty,(solve_iff _ _ _).mpr (win_accepted p q),?_⟩
  intro a i
  change Var [Unknown d] a at i
  cases i with
  | vz => exact ⟨all_two (bare_witness p d) empty_two,no_symbol (bare_witness p d)⟩
  | vs j => cases j

theorem pure_reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ PureSolvable (instanceOf M) :=
  ⟨fun h => pure_solution ((board_iff M).mp h) _,fun h => (reduction M).mpr (pure_implies h)⟩

theorem all_conventions (M : Queue.Machine m) :
    PureInput (instanceOf M) ∧
    (PureSolvable (instanceOf M) ↔ Solvable (instanceOf M)) ∧
    (Solvable (instanceOf M) ↔ OpenSolvable (instanceOf M)) :=
  ⟨pure_input M,(pure_reduction M).symm.trans (reduction M),(Matching.open_iff _).symm⟩

end Matching.Adversary.Arena.Code
