import Saving

/-! Use one experiment per index across all components. Every copy of
    a component in the input receives the same change. -/
namespace Matching.Tally
open Visibility Interpolation

variable {Γ : Ctx} {a : Ty} {w : Price} {P : Problem}

def mass (w : Price) : {Γ : Ctx} → Sub Γ [] → Nat
  | [], _ => 0
  | _ :: _, σ => mass w (fun i => σ (.vs i)) + count w closedRoles false (σ .vz)

def vary (w : Price) (p : Mode) : {Γ : Ctx} → Sub Γ [] → Sub Γ []
  | [], _ => Matching.empty
  | _ :: Γ, σ =>
    let τ : Sub Γ [] := fun i => σ (.vs i)
    push (cut w p closedRoles false (mass w τ) (σ .vz)).1 (vary w p τ)

def Normal (σ : Sub Γ []) := ∀ {b} (x : Var Γ b), Long (σ x)

theorem baseline (w : Price) (σ : Sub Γ []) : @vary w none Γ σ = @σ := by
  induction Γ with
  | nil => exact empty_unique _ _
  | cons a Γ ih =>
    funext b x
    cases x with
    | vz =>
      exact congrArg Prod.fst (original w _ closedRoles false _)
    | vs i =>
      exact congrFun (congrFun (ih (fun x => σ (.vs x))) _) i

theorem variation (w : Price) (σ : Sub Γ []) (l : Normal σ) {b : Ty} (x : Var Γ b) :
    Stable w b (fun p => eval rigid reflectVars (vary w p σ x)) := by
  induction x with
  | vz =>
    exact (cut_stable (w := w) (σ .vz) closedRoles false (mass w (fun i => σ (.vs i)))
      closedEnv (by intro _ i; cases i)).1 (l .vz)
  | vs x ih => exact ih (fun i => σ (.vs i)) (fun i => l (.vs i))

theorem shorter (free : FreeSpare w) (σ : Sub Γ []) (l : Normal σ) (j : Nat) :
    Normal (vary w (some j) σ) := by
  intro b x
  induction x with
  | vz =>
    exact ((cut_saves free (σ .vz) closedRoles false (mass w (fun i => σ (.vs i))) j).1
      (l .vz)).1
  | vs x ih => exact ih (fun i => σ (.vs i)) (fun i => l (.vs i))

theorem packed (free : FreeSpare w) (σ : Sub Γ []) (l : Normal σ) (j : Nat) (a : Ty) :
    Saves w j 0 (mass w σ) (code (pack a σ)) (code (pack a (vary w (some j) σ))) := by
  induction Γ generalizing a with
  | nil => exact empty _ _ _ _
  | cons b Γ ih =>
    let τ : Sub Γ [] := fun i => σ (.vs i)
    have z := ih τ (fun i => l (.vs i)) (b ⇒ a)
    have u := ((cut_saves free (σ .vz) closedRoles false (mass w τ) j).1 (l .vz)).2
    have v := ren_saves (shift (a := domains Γ (b ⇒ a))) u
    unfold pack at z ⊢
    simp only [code,feed,mass] at z ⊢
    apply join b z
    rw [Nat.zero_add]
    exact v

theorem control (w : Price) (P : Problem) (σ : Candidate P) (l : Normal σ) :
    ∃ bad : List Nat, bad.length ≤ total w P.result (nf (sub σ P.lhs)) ∧
      ∀ j, j ∉ bad → nf (sub (vary w (some j) σ) P.lhs) = nf (sub σ P.lhs) := by
  let e : Envs P.unknowns := fun p {_} i => eval rigid reflectVars (vary w p σ i)
  have ok : ∀ {b} (x : Var P.unknowns b), Stable w b (fun p => e p x) :=
    fun x => variation w σ l x
  have h := (read_reflect w _).1 _ (stable_term P.lhs e ok)
  have eq (p : Mode) :
      (bridge P.result).down (Interpreted P.lhs e p) 0 =
        nf (sub (vary w p σ) P.lhs) := by
    rw [nf,eval_sub]; rfl
  obtain ⟨bad,d,r⟩ := h 0
  dsimp only at d r
  rw [eq,baseline] at d
  refine ⟨bad,d,?_⟩
  intro k hk
  have z := r k hk
  rw [eq,eq,baseline] at z
  exact z

theorem reduce (free : FreeSpare w) (σ : Candidate P) (l : Normal σ) (s : Solves P σ)
    (high : total w P.result (nf P.rhs) < mass w σ) :
    ∃ t, AtomPath.Fits P t ∧
      heads (code t) ≤ heads (code (pack P.result σ)) ∧
      extra (code t) < extra (code (pack P.result σ)) ∧
      (FreeLeaves w → heads (code t) < heads (code (pack P.result σ))) := by
  obtain ⟨bad,d,r⟩ := control w P σ l
  have e := Conv.same_nf s
  rw [e] at d
  obtain ⟨j,le,fresh⟩ := missing bad d
  have z := packed free σ l j P.result
  have sol := conv_iff.mpr ((r j fresh).trans e)
  exact ⟨_,⟨⟨_,rfl,shorter free σ l j⟩,(unpack P.lhs _).trans sol⟩,z.1,
    z.2.2 (Nat.zero_le _) (by omega)⟩

end Matching.Tally
