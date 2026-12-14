import AdvDirectWitness

/-! # One atom, no constants and order at most seven throughout

It is not enough to inspect the result and the unknown. An input or
a witness could contain a higher-order redex, or mention another atom
inside a binder. We check the type of every subterm in both inputs and
in the whole family of witnesses. -/

namespace Matching.Adversary.Direct

open Probe Arena Arena.Paths Arena.Code
open Probe.Level (one two big)
open Powers (Model count offset Tape Counts dark black)
open Trim (o U C A)
open Trace (Base)
variable {I J K : Type} {d n m l : Nat} {a b : Ty} {Γ : Ctx}
variable {B : Board (Fin d)}

open Powers (nil numeral)
variable {Δ : Ctx}

def Small (a : Ty) := Pure a ∧ a.order ≤ 6
def Fits (a : Ty) := Pure a ∧ a.order ≤ 7

theorem wide (h : Small a) : Fits a := ⟨h.1,Nat.le.step h.2⟩

theorem codomain (h : Fits (a ⇒ b)) : Fits b :=
  ⟨h.1.2,Nat.le_trans (Nat.le_max_right _ _) h.2⟩

theorem lam_type (p : Small a) (q : Fits b) : Fits (a ⇒ b) :=
  ⟨⟨p.1,q.1⟩,Nat.max_le.mpr ⟨Nat.succ_le_succ p.2,q.2⟩⟩

theorem small_o : Small o := ⟨rfl,by decide⟩
theorem small_U : Small U := ⟨⟨rfl,rfl⟩,by decide⟩
theorem small_C : Small C := ⟨⟨small_U.1,small_U.1⟩,by decide⟩
theorem small_A : Small A := ⟨⟨small_C.1,small_C.1⟩,by decide⟩

theorem small_box (d) : Small (Box d) :=
  ⟨pure_box d,Nat.le_trans (box_order d) (by decide)⟩

theorem small_finish (d) : Small (Finish d) := by
  refine ⟨⟨pure_box _,small_A.1⟩,?_⟩
  change max ((Box d).order+1) 4 ≤ 6
  have := box_order d
  omega

theorem small_branch (d) : Small (Branch d) := by
  refine ⟨⟨pure_box _,pure_box _,small_A.1⟩,?_⟩
  change max ((Box d).order+1) (max ((Box d).order+1) 4) ≤ 6
  have := box_order d
  omega

theorem small_visit (d) : Small (Visit d) := by
  refine ⟨⟨pure_box _,pure_box _,(small_branch _).1,small_A.1⟩,?_⟩
  have := box_order d
  change max ((Box d).order+1) (max ((Box d).order+1)
    (max ((max ((Box d).order+1) (max ((Box d).order+1) 4))+1) 4)) ≤ 6
  omega

theorem fits_goal (d) : Fits (Goal d) :=
  lam_type (small_box _) (lam_type (small_box _) (lam_type (small_finish _)
    (lam_type (small_visit _) (lam_type (small_visit _) (lam_type (small_visit _)
      (wide small_A))))))

def Simple : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, _, .var _ => True
  | _, _, .con _ => False
  | _, _, .app f t => Simple f ∧ Simple t
  | _, _, @Tm.lam a _ _ t => Small a ∧ Simple t

def Every : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, a, .var _ => Fits a
  | _, _, .con _ => False
  | _, b, .app f t => Fits b ∧ Every f ∧ Every t
  | _, _, @Tm.lam a _ b t => Fits (a ⇒ b) ∧ Every t

def ContextFits (Γ : Ctx) := ∀ {a : Ty}, Var Γ a → Fits a

theorem fits_type {t : Tm Γ a} (h : Every t) : Fits a := by
  cases t with
  | var => exact h
  | con => exact False.elim h
  | app | lam => exact h.1

theorem every {t : Tm Γ a} (h : Simple t) (g : ContextFits Γ) : Every t := by
  induction t with
  | var i => exact g i
  | con => exact False.elim h
  | app f x ih k =>
    have l := ih h.1 g
    exact ⟨codomain (fits_type l),l,k h.2 g⟩
  | lam _ ih =>
    have l := ih h.2 (by
      intro b i
      cases i with
      | vz => exact wide h.1
      | vs j => exact g j)
    exact ⟨lam_type h.1 (fits_type l),l⟩

theorem no_symbol {t : Tm Γ a} (h : Simple t) : symbols t = [] := by
  induction t with
  | var => rfl
  | con => exact False.elim h
  | app _ _ l r => rw [symbols,l h.1,r h.2]; rfl
  | lam _ l => exact l h.2

theorem simple_ren {t : Tm Γ a} (h : Simple t) (ρ : Ren Γ Δ) : Simple (ren ρ t) := by
  induction t generalizing Δ with
  | var => trivial
  | con => exact False.elim h
  | app _ _ l r => exact ⟨l h.1 ρ,r h.2 ρ⟩
  | lam _ l => exact ⟨h.1,l h.2 (rlift ρ)⟩

theorem simple_word {f : Tm Γ U} {x : Tm Γ o} (h : Simple f) (k : Simple x) (n) :
    Simple (Powers.word f x n) := by
  induction n with
  | zero => exact k
  | succ _ l => exact ⟨h,l⟩

theorem simple_numeral (n) : Simple (numeral (Γ := Γ) n) :=
  by refine ⟨small_U,small_o,simple_word ?_ ?_ n⟩ <;> exact True.intro

theorem simple_join {v u : Tm Γ C} (p : Simple v) (q : Simple u) : Simple (Powers.join v u) :=
  ⟨⟨⟨small_C,small_C,small_U,True.intro,True.intro,True.intro⟩,p⟩,q⟩

theorem simple_clean : Simple (cleanTm (Γ := Γ)) :=
  ⟨small_C,small_U,small_o,⟨True.intro,small_o,True.intro⟩,⟨True.intro,True.intro⟩,True.intro⟩

theorem simple_watch (n) : Simple (watchTm (Γ := Γ) n) := by
  refine ⟨small_C,small_C,small_U,small_o,simple_word ?_ ?_ n⟩
  · exact ⟨True.intro,small_o,True.intro⟩
  · exact ⟨⟨True.intro,small_o,⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩

theorem simple_pass {v u : Tm Γ C} (p : Simple v) (q : Simple u) : Simple (passTm v u) :=
  ⟨⟨simple_watch 1,p⟩,q⟩

theorem simple_marks {x : Inputs d Γ} {v : Tm Γ C} (p : ∀ i, Simple (x i)) (q : Simple v) :
    Simple (marksTm x v) := by
  induction d with
  | zero => exact q
  | succ _ ih => exact ⟨⟨simple_watch 3,p 0⟩,ih (x := fun i => x i.succ) (fun i => p _)⟩

theorem simple_supply {t : StateTm d Γ} {x : Inputs d Γ} (p : Simple t) (q : ∀ i, Simple (x i)) :
    Simple (supply t x) := by
  induction d with
  | zero => exact p
  | succ _ ih => exact ih (t := .app t (x 0)) (x := fun i => x i.succ) ⟨p,q 0⟩ (fun i => q _)

theorem simple_pack (f : Body d Γ)
    (p : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (x : Inputs d Δ), (∀ i, Simple (x i)) → Simple (f ρ x)) :
    Simple (pack f) := by
  induction d generalizing Γ with
  | zero => exact p _ _ (fun i => Fin.elim0 i)
  | succ k ih =>
    rw [pack]
    refine ⟨small_C,ih _ ?_⟩
    intro Δ ρ x q
    apply p
    intro i
    cases i using Fin.cases with
    | zero => exact True.intro
    | succ j => exact q j

theorem simple_guard {t : StateTm d Γ} (p : Simple t) : Simple (guardTm t) :=
  simple_pack _ (fun ρ _ q => simple_marks q ⟨simple_clean,simple_supply (simple_ren p ρ) q⟩)

theorem simple_token (w : Mode (Fin d)) (i) : Simple (tokenTm (Γ := Γ) w i) := by
  apply simple_guard
  apply simple_pack
  intro Δ ρ x q
  induction List.finRange d with
  | nil => exact simple_numeral 1
  | cons j _ ih =>
    apply simple_join _ ih
    unfold select
    split
    · exact q _
    · exact simple_numeral 1


variable {s t : StateTm d Γ} {u : RepliesTm d Γ}

theorem simple_recipe (hs : Simple s) (ht : Simple t) (hu : ∀ i, Simple (u i))
    {x : Tm Γ C} (hx : Simple x) (r : Recipe (Fin d)) :
    Simple (use (syntaxOps s t u) x r) := by
  induction r with
  | seed => exact hx
  | unit => exact simple_numeral 1
  | double => exact simple_numeral 2
  | mul _ _ f g => exact simple_join f g
  | left _ f => exact simple_supply hs f
  | right _ f => exact simple_supply ht f
  | child i _ h => exact ⟨hu i,h⟩

theorem simple_body (hs : Simple s) (ht : Simple t) (hu : ∀ i, Simple (u i))
    (r : Recipe (Fin d)) : Simple (bodyTm s t u r) := by
  refine ⟨small_C,simple_recipe (simple_ren hs shift) (simple_ren ht shift)
    (u := fun i => ren shift (u i)) (fun i => simple_ren (hu i) shift) ?_ r⟩
  exact True.intro

theorem simple_sample (hs : Simple s) : Simple (sampleTm s) :=
  simple_supply hs (x := fun _ => numeral 1) (fun _ => simple_numeral 1)

theorem simple_test {v x : Tm Γ C} (p : Simple v) (q : Simple x) :
    Simple (testTm v x) := ⟨⟨simple_watch 3,p⟩,q⟩

theorem simple_square {h : Tm Γ A} {x : Tm Γ C} (p : Simple h) (q : Simple x) :
    Simple (squareTm h x) := by
  refine ⟨⟨⟨small_A,small_C,?_⟩,p⟩,q⟩
  let v : Tm (C :: A :: Γ) A := .var (.vs .vz)
  have k : Simple (.app v (numeral 1)) := ⟨True.intro,simple_numeral 1⟩
  exact simple_join (simple_join k k) (u := .app v (.var .vz)) ⟨True.intro,True.intro⟩

theorem simple_halt (B : Board (Fin d)) (m : Mode (Fin d)) :
    Simple (haltTm (Γ := Γ) B m) := by
  refine ⟨small_box _,small_C,?_⟩
  unfold endBody
  refine simple_test ?_ ?_
  · exact True.intro
  refine simple_test (simple_sample ?_) ?_
  · exact True.intro
  refine simple_square (simple_body ?_ ?_ ?_ _) ?_
  · exact True.intro
  · exact True.intro
  · exact fun _ => ⟨small_C,True.intro⟩
  · exact True.intro

theorem simple_call {h : Tm Γ (Branch d)} (k : Simple h) (m : Mode (Fin d)) (i) :
    Simple (callTm m h i) :=
  ⟨⟨k,simple_token _ _⟩,simple_token _ _⟩

theorem simple_action (B : Board (Fin d)) (P : Palette (Fin d)) (a : Act) (m g) :
    Simple (actionTm (Γ := Γ) B P a m g) := by
  refine ⟨small_box _,small_box _,small_branch _,small_C,?_⟩
  unfold actBody
  dsimp only
  refine simple_test ?_ ?_
  · exact True.intro
  refine simple_test (simple_sample ?_) ?_
  · exact True.intro
  refine simple_test (simple_sample ?_) ?_
  · exact True.intro
  apply simple_test
  · refine ⟨simple_call ?_ _ _,simple_numeral 1⟩
    exact True.intro
  · refine simple_square (simple_body ?_ ?_ ?_ _) ?_
    · exact True.intro
    · exact True.intro
    · intro i
      apply simple_call
      exact True.intro
    · exact True.intro

theorem simple_run (B : Board (Fin d)) (P : Palette (Fin d)) {v : Tm Γ (Goal d)}
    (h : Simple v) (r : TestRow d 1) : Simple (runTm B P v r) :=
  ⟨⟨⟨⟨⟨⟨h,simple_token _ _⟩,simple_token _ _⟩,simple_halt _ _⟩,
    simple_action _ _ _ _ _⟩,simple_action _ _ _ _ _⟩,simple_action _ _ _ _ _⟩

theorem simple_step {h : Tm Γ A} {x : Tm Γ C} (p : Simple h) (q : Simple x)
    (k : Pack.Kind) : Simple (Pack.stepTm k h x) := by
  have a : Simple (Pack.markTm k h) := ⟨p,simple_numeral _⟩
  have b : Simple (Pack.nextTm k h x) := by
    cases k with
    | guard | close => exact q
    | hit => exact ⟨p,q⟩
  exact simple_pass a (simple_join (simple_join a a) b)

theorem simple_list (B : Board (Fin d)) (P : Palette (Fin d)) {v : Tm Γ (Goal d)}
    (h : Simple v) (l : List (Pack.Item (Fin d))) : Simple (checkList B P v l) := by
  induction l with
  | nil => exact simple_numeral 2
  | cons i _ ih =>
    refine ⟨⟨⟨small_A,small_C,?_⟩,simple_run B P h i.2⟩,ih⟩
    apply simple_step <;> exact True.intro

theorem simple_program (p : Plan n) (f : Frame Γ d n) : Simple (program f p) := by
  induction p generalizing Γ with
  | stop => exact ⟨True.intro,True.intro⟩
  | step _ _ _ _ ih =>
    exact ⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,small_box _,small_box _,ih (below f)⟩

theorem simple_witness (d : Nat) (p : Plan 1) : Simple (witness d p) :=
  ⟨small_box _,small_box _,small_finish _,small_visit _,small_visit _,small_visit _,
    simple_program p _⟩

def Restricted (Q : Problem) :=
  Q.alphabet = [] ∧ (∃ a, Q.unknowns = [a] ∧ Pure a ∧ a.order = 7) ∧
  Q.result = C ∧ HEq Q.rhs (numeral (Γ := []) 2) ∧ Every Q.lhs ∧ Every Q.rhs

def SimpleSolvable (Q : Problem) := ∃ σ : Candidate Q, Solves Q σ ∧
  ∀ {a} (i : Var Q.unknowns a), Every (σ i) ∧ symbols (σ i) = []

theorem singleton (d : Nat) : ContextFits [Goal d] := by
  intro a i
  cases i with
  | vz => exact fits_goal d
  | vs j => cases j

theorem fixed_shape (M : Queue.Machine m) : Restricted (fixed M) := by
  have x : Simple (fixed M).lhs :=
    simple_list (board M) (canonical (m+6)) (v := .var (.vz (Γ := []))) True.intro _
  have y : Simple (fixed M).rhs := simple_numeral 2
  refine ⟨?_,⟨Goal (m+9),rfl,(fits_goal _).1,goal_order (m+8)⟩,rfl,HEq.rfl,
    every x (singleton _),every y (fun i => nomatch i)⟩
  change symbols (fixed M).lhs ++ symbols (fixed M).rhs = []
  rw [no_symbol x,no_symbol y]
  rfl

theorem simple_reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ SimpleSolvable (fixed M) := by
  constructor
  · intro h
    obtain ⟨p,k⟩ := (board_iff M).mp h
    refine ⟨push (witness (m+9) p) empty,solves _ (canonical (m+6)) p k,?_⟩
    intro a i
    change Var [Goal (m+9)] a at i
    cases i with
    | vz =>
      have e := simple_witness (m+9) p
      exact ⟨every e (fun i => nomatch i),no_symbol e⟩
    | vs j => cases j
  · rintro ⟨σ,h,_⟩
    exact (reduction M).mpr ⟨σ,h⟩

theorem all_conventions (M : Queue.Machine m) :
    Restricted (fixed M) ∧ (SimpleSolvable (fixed M) ↔ Solvable (fixed M)) ∧
      (Solvable (fixed M) ↔ OpenSolvable (fixed M)) :=
  ⟨fixed_shape M,(simple_reduction M).symm.trans (reduction M),(Matching.open_iff _).symm⟩

end Matching.Adversary.Direct
