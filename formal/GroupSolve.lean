import GroupAll

/-! A sufficient budget for leaf recovery for all unknowns. An
unrestricted input may need to distinguish candidates which satisfy
the very same leaf tests. -/
namespace Matching.Group

open Rows CallDemand

variable {F : Frame} {K : Sig} {d k : Nat} {h : 2 ≤ d} {Γ : Ctx}
  {P : Problem} {e : Tuple P}

def budget (P : Problem) :=
  max 3 (peak (P.unknowns.map (fun a => (testsAt (frame P.rhs) a 1).length)))

theorem fits (P : Problem) : 3 ≤ budget P := Nat.le_max_left _ _

theorem one (P : Problem) : 1 ≤ budget P := Nat.le_trans (by decide : 1 ≤ 3) (fits P)

def Agrees (P : Problem) (h : 2 ≤ d) (e g : Tuple P) :=
  ∀ {a} (j : Var P.unknowns a), SameLeaves (frame P.rhs) P.alphabet h a (e j) (g j)

theorem collect {u : Assignment F.Base Γ}
    (w : ∀ {a} (j : Var Γ a), ∃ t : Tm [] a, Uses K t ∧ SameLeaves F K h a (u j) (F.denote t)) :
    ∃ σ : Sub Γ [], ∀ {a} (j : Var Γ a),
      Uses K (σ j) ∧ SameLeaves F K h a (u j) (F.denote (σ j)) := by
  induction Γ with
  | nil => exact ⟨empty,fun j => nomatch j⟩
  | cons _ _ ih =>
    obtain ⟨t,v,r⟩ := w .vz
    obtain ⟨σ,g⟩ := ih (u := fun j => u (.vs j)) (fun j => w (.vs j))
    refine ⟨push t σ,?_⟩
    intro _ j
    cases j with
    | vz => exact ⟨v,r⟩
    | vs j => exact g j

theorem simultaneous (p : Retains P (one P) e) :
    ∃ σ : Candidate P, (∀ {a} (j : Var P.unknowns a), Uses P.alphabet (σ j)) ∧
      Agrees P (d := 3) (by decide) e (values (frame P.rhs) σ) := by
  have w {a} (j : Var P.unknowns a) :
      ∃ t : Tm [] a, Uses P.alphabet t ∧
        SameLeaves (frame P.rhs) P.alphabet (d := 3) (by decide) a (e j)
          ((frame P.rhs).denote t) := by
    apply closed_tests (Nat.le_refl 3) (fits P) (p j)
    exact Nat.le_trans (le_peak (List.mem_map.mpr ⟨a,j.mem,rfl⟩)) (Nat.le_max_right _ _)
  obtain ⟨σ,z⟩ := collect (u := e) w
  exact ⟨σ,fun j => (z j).1,fun j => (z j).2⟩

def Stable (P : Problem) (e : Tuple P) :=
  ∀ g : Tuple P, Retains P (one P) g → Agrees P (d := 3) (by decide) e g → Reads P g

theorem realized {σ : Candidate P} (p : Reads P (values (frame P.rhs) σ)) : Solves P σ := by
  let F := frame P.rhs
  have q : F.observe (sub σ P.lhs) = some (nf P.rhs) := by
    unfold Frame.observe Frame.denote
    rw [eval_sub]
    exact p
  exact conv_iff.mpr (((F.accurate_nf _).1 _ q).symm)

theorem yes (p : Retains P (one P) e) (g : Stable P e) : Solvable P := by
  obtain ⟨σ,u,x⟩ := simultaneous p
  exact ⟨σ,realized (g _ (fun j => passes_named ⟨_,u j,rfl⟩ _) x)⟩

def OnlyLeaves (P : Problem) (h : 2 ≤ d) (e : Tuple P) :=
  ∀ {a} (j : Var P.unknowns a) q, Valid (frame P.rhs) P.alphabet h a q →
    ∀ c, RootBit.Down (frame P.rhs) P.alphabet h (RootBit.target P)
      (.atom a.result) (CallCode.slot (frame P.rhs) a q) c →
    ask (frame P.rhs) a (e j) q = some c → Leaf c

theorem stable (p : Retains P (one P) e) (r : Reads P e)
    (z : OnlyLeaves P (d := 3) (by decide) e) : Stable P e := by
  have s {u : Tuple P} (w : Retains P (one P) u) :
      InModel (frame P.rhs) P.alphabet (d := 3) (by decide) u :=
    fun j => enter (decrease (hk := (by decide : 1 ≤ 3)) (fits P) (w j))
  intro g t x
  apply RootBit.read (d := 3) (h := by decide) r
  intro a j
  exact RootBit.compare (s p j) (s t j)
    (fun q v c y u => (x j q v c (z j q v c y u)).mp u)

/-- It suffices that some retained tuple is stable whenever any
retained tuple reads the target. -/
def Criterion (P : Problem) :=
  ∀ e : Tuple P, Reads P e → Retains P (one P) e →
    ∃ g : Tuple P, Retains P (one P) g ∧ Stable P g

theorem exact_budget (c : Criterion P) :
    Solvable P ↔ ∃ e : Tuple P, Reads P e ∧ Retains P (one P) e := by
  constructor
  · intro s
    obtain ⟨e,x,r⟩ := Rows.simultaneous s
    exact ⟨e,read_of_win x,r _ (one P)⟩
  · rintro ⟨e,r,p⟩
    obtain ⟨_,u,g⟩ := c e r p
    exact yes u g

theorem stops (c : Criterion P) : LimitTest.Suffices P :=
  fun e r p => (exact_budget c).mpr ⟨e,r,(LimitTest.universal_iff e).mp p _ (one P)⟩

def solve (P : Problem) (c : Criterion P) := LimitTest.solve P (stops c)

theorem correct (c : Criterion P) : solve P c = true ↔ Solvable P :=
  LimitTest.correct (stops c)

end Matching.Group
