import CallDemand

/-! If a negative instance is missed, choose a universal assignment
with an inclusion-maximal set of components denoted by closed terms.
No remaining component can pass even a single sound plan by itself. -/
namespace Matching.CallDemand

open Rows LimitTest

variable {Γ : Ctx} {F : Frame} {K : Sig} {a : Ty} {P : Problem} {d : Nat} {h : 2 ≤ d}

/-- Finite set of indices, arbitrary predicate on tuples. -/
theorem maximize {X : Type} (p : X → Prop) (sat : ∃ x, p x)
    (has : ∀ {a}, Var Γ a → X → Prop) :
    ∃ x, p x ∧ ∀ y, p y → (∀ {a} (i : Var Γ a), has i x → has i y) →
      ∀ {a} (i : Var Γ a), has i y → has i x := by
  induction Γ generalizing p with
  | nil =>
    obtain ⟨x,hx⟩ := sat
    exact ⟨x,hx,fun _ _ _ _ i => nomatch i⟩
  | cons a Γ ih =>
    by_cases z : ∃ x, p x ∧ has .vz x
    · obtain ⟨x,⟨px,hx⟩,m⟩ := ih (fun x => p x ∧ has .vz x) z (fun i => has (.vs i))
      refine ⟨x,px,?_⟩
      intro y py le b i
      cases i with
      | vz => exact fun _ => hx
      | vs j => exact m y ⟨py,le .vz hx⟩ (fun i => le (.vs i)) j
    · obtain ⟨x,px,m⟩ := ih p sat (fun i => has (.vs i))
      refine ⟨x,px,?_⟩
      intro y py le b i
      cases i with
      | vz => exact fun e => (z ⟨y,py,e⟩).elim
      | vs j => exact m y py (fun i => le (.vs i)) j

def Named (F : Frame) (K : Sig) (a : Ty) (v : F.Value a) :=
  ∃ t : Tm [] a, Uses K t ∧ v = F.denote t

theorem collect (e : Assignment F.Base Γ) (p : ∀ {a} (i : Var Γ a), Named F K a (e i)) :
    ∃ σ : Sub Γ [], ∀ {a} (i : Var Γ a), e i = F.denote (σ i) := by
  induction Γ with
  | nil => exact ⟨empty,fun i => nomatch i⟩
  | cons a Γ ih =>
    obtain ⟨t,_,u⟩ := p .vz
    obtain ⟨σ,q⟩ := ih (fun j => e (.vs j)) (fun j => p (.vs j))
    refine ⟨push t σ,?_⟩
    intro b i
    cases i with
    | vz => exact u
    | vs j => exact q j

theorem passes_named {v : F.Value a} (p : Named F K a v)
    {k : Nat} (hk : 1 ≤ k) : Pass K F.interp hk a v := by
  obtain ⟨t,u,rfl⟩ := p
  unfold Pass
  apply evaluate t u (fun _ => F.env)
  intro _ i
  cases i

abbrev Tuple (P : Problem) := Assignment (frame P.rhs).Base P.unknowns

def Good (P : Problem) (e : Tuple P) := Reads P e ∧ Universal P e

def Fixed (P : Problem) (e : Tuple P) :=
  Good P e ∧ ∀ g : Tuple P, Good P g →
    (∀ {a} (i : Var P.unknowns a), Named (frame P.rhs) P.alphabet a (e i) →
      Named (frame P.rhs) P.alphabet a (g i)) →
    ∀ {a} (i : Var P.unknowns a), Named (frame P.rhs) P.alphabet a (g i) →
      Named (frame P.rhs) P.alphabet a (e i)

theorem choose_fixed (s : ∃ e : Tuple P, Good P e) : ∃ e : Tuple P, Fixed P e := by
  obtain ⟨e,z,m⟩ := maximize (Good P) s (Γ := P.unknowns)
    (fun {a} i g => Named (frame P.rhs) P.alphabet a (g i))
  exact ⟨@e,z,m⟩

theorem some_missing {e : Tuple P} (r : Reads P e) (no : ¬ Solvable P) :
    ∃ a, ∃ i : Var P.unknowns a, ¬ Named (frame P.rhs) P.alphabet a (e i) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨σ,w⟩ := collect (F := frame P.rhs) (K := P.alphabet) e
    (fun {a} i => Classical.byContradiction (fun n => bad ⟨a,i,n⟩))
  have eq : @e = @values _ (frame P.rhs) σ := by
    funext _ i
    exact w i
  rw [eq] at r
  let F := frame P.rhs
  have q : F.observe (sub σ P.lhs) = some (nf P.rhs) := by
    unfold Frame.observe Frame.denote
    rw [eval_sub]
    exact r
  exact no ⟨σ,conv_iff.mpr (((F.accurate_nf _).1 _ q).symm)⟩

theorem change (e : Assignment F.Base Γ) (i : Var Γ a) (v : F.Value a) :
    ∃ g : Assignment F.Base Γ, g i = v ∧
      ∀ {b} (j : Var Γ b), g j = e j ∨ ∃ p : b = a, (p ▸ j : Var Γ a) = i := by
  classical
  let g : Assignment F.Base Γ := fun {b} j =>
    if p : b = a then if (p ▸ j : Var Γ a) = i then p.symm ▸ v else e j else e j
  refine ⟨@g,by simp [g],?_⟩
  intro b j
  by_cases p : b = a
  · subst b
    by_cases q : j = i
    · exact Or.inr ⟨rfl,q⟩
    · exact Or.inl (by simp [g,q])
  · exact Or.inl (by simp [g,p])


def Serves (P : Problem) (h : 2 ≤ d) (e : Tuple P)
    (D : Needs (frame P.rhs) P.unknowns) (i : Var P.unknowns a)
    (v : (frame P.rhs).Value a) :=
  ∀ q, D i q → Valid (frame P.rhs) P.alphabet h a q →
    Keeps (frame P.rhs) a (e i) v q

/-- Other components need not be represented, and a trace need not
test the whole semantic value of i. -/
theorem locked {e : Tuple P} (fix : Fixed P e)
    {D : Needs (frame P.rhs) P.unknowns} (pl : Plan P h e D) (i : Var P.unknowns a)
    {v : (frame P.rhs).Value a} (nv : Named (frame P.rhs) P.alphabet a v)
    (sv : Serves P h e D i v) : Named (frame P.rhs) P.alphabet a (e i) := by
  obtain ⟨g,at_i,other⟩ := change (F := frame P.rhs) e i v
  have ns : ∀ {b} (j : Var P.unknowns b), g j = e j ∨
      Named (frame P.rhs) P.alphabet b (g j) := by
    intro b j
    rcases other j with eq | ⟨rfl,rfl⟩
    · exact .inl eq
    · exact .inr (at_i.symm ▸ nv)
  have ug : Universal P g := by
    apply (universal_iff g).mpr
    intro k hk b j
    rcases ns j with eq | n
    · exact (congrArg (Pass P.alphabet (frame P.rhs).interp hk b) eq.symm).mp
        ((universal_iff e).mp fix.1.2 k hk j)
    · exact passes_named n hk
  have rg : Reads P g := by
    apply read fix.1.1 pl (inside_of_universal ug h)
    intro b j q askq valid
    rcases other j with eq | ⟨rfl,rfl⟩
    · exact (congrArg (fun y => Keeps (frame P.rhs) b (e j) y q) eq.symm).mp (fun _ w => w)
    · exact (congrArg (fun y => Keeps (frame P.rhs) b (e j) y q) at_i.symm).mp
        (sv q askq valid)
  apply fix.2 g ⟨rg,ug⟩ _ i (at_i.symm ▸ nv)
  intro b j old
  rcases ns j with eq | n
  · rwa [eq]
  · exact n

def Moves (P : Problem) (e : Tuple P) :=
  ∃ d, ∃ h : 2 ≤ d, ∃ D : Needs (frame P.rhs) P.unknowns,
    Plan P h e D ∧ ∃ a, ∃ i : Var P.unknowns a,
    ¬ Named (frame P.rhs) P.alphabet a (e i) ∧
    ∃ v, Named (frame P.rhs) P.alphabet a v ∧ Serves P h e D i v

theorem no_move {e : Tuple P} (fix : Fixed P e) : ¬ Moves P e := by
  rintro ⟨_,_,_,p,_,i,n,_,nv,s⟩
  exact n (locked fix p i nv s)

theorem obstruction (bad : ¬ Suffices P) :
    ∃ e : Tuple P, Fixed P e ∧ (∃ a, ∃ i : Var P.unknowns a,
      ¬ Named (frame P.rhs) P.alphabet a (e i)) ∧ ¬ Moves P e := by
  have z : ∃ e : Tuple P, Good P e := by
    apply Classical.byContradiction
    exact fun no => bad (fun e r u => (no ⟨@e,r,u⟩).elim)
  obtain ⟨e,f⟩ := choose_fixed z
  exact ⟨@e,f,some_missing f.1.1 (fun s => bad (fun _ _ _ => s)),no_move f⟩

theorem sufficient (step : ∀ e : Tuple P, Good P e →
    (∃ a, ∃ i : Var P.unknowns a, ¬ Named (frame P.rhs) P.alphabet a (e i)) →
    Moves P e) : Suffices P := by
  apply Classical.byContradiction
  intro no
  obtain ⟨e,f,w,z⟩ := obstruction no
  exact z (step e f.1 w)

end Matching.CallDemand
