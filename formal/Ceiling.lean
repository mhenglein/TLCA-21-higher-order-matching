import SampleFold

/-! Omit requests whose final atom has a single closed upper bound.
The bound is only required at the comparison budget used in the proof. -/
namespace Matching.Ceiling

open Rows

variable {F : Frame} {K : Sig} {a : Ty} {b d k : Nat} {h : 2 ≤ d} {P : Problem}

def Top (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) :=
  ∃ u : Tm [] a, Uses K u ∧ ∀ v, Inside F K h a v → Below F K h a v (F.denote u)

theorem denoted {u : Tm [] a} (p : Uses K u) : Inside F K h a (F.denote u) :=
  (sides (term_below (h := h) (F := F) u p F.env F.env (fun x => nomatch x))).1

theorem slots {i : Nat} (u : Tm [] (.atom i)) (p : Uses K u)
    (q : ∀ v, Inside F K h (.atom i) v → ∀ n,
      Positive.Extends (F.read v n) (F.read (F.denote u) n)) :
    Top F K h (.atom i) :=
  ⟨u,p,fun _ hv => ⟨hv,denoted p,q _ hv⟩⟩

theorem result (a : Ty) (p : Top F K h (.atom a.result)) : Top F K h a := by
  induction a with
  | atom => exact p
  | arr c e _ ih =>
    obtain ⟨u,hu,g⟩ := ih p
    let w : Tm [] (c ⇒ e) := .lam (ren shift u)
    have hw : Uses K w := Samples.rename_uses u hu shift
    refine ⟨w,hw,?_⟩
    intro f hf
    apply (diagonal hf (denoted hw)).mpr
    intro x hx
    have eq : F.denote w x = F.denote u := by
      change eval F.interp (extend x F.env) (ren shift u) = _
      rw [eval_ren]
      rfl
    rw [eq]
    exact g _ (inside_app hf hx)

def Roots (P : Problem) (G : Samples.Chart (frame P.rhs) b) (h : 2 ≤ d) :=
  ∀ a ∈ P.unknowns, Top (frame P.rhs) P.alphabet h (.atom a.result) ∨
    ∃ t, G.need t a ∧ G.ctx t = [] ∧ 0 < G.n t

variable {G : Samples.Chart (frame P.rhs) b}

theorem components (roots : Roots P G h) (cl : G.Rules P.alphabet h)
    (hk : 1 ≤ k) (ld : d ≤ k) (lb : b ≤ k)
    (e : Assignment (frame P.rhs).Base P.unknowns) (p : Retains P hk e)
    {a} (x : Var P.unknowns a) :
    ∃ u : Tm [] a, Below (frame P.rhs) P.alphabet h a (e x) ((frame P.rhs).denote u) := by
  rcases roots a x.mem with top | ⟨t,m,he,hg⟩
  · obtain ⟨u,_,q⟩ := result a top
    exact ⟨u,q _ (enter (decrease (hk := Nat.le_trans (by decide : 1 ≤ 2) h) ld (p x)))⟩
  · exact Samples.Chart.close he hg
      (Directed.passes_of_retains (Samples.Chart.closed cl) ld lb p x t m)

theorem exact_budget (roots : Roots P G h) (cl : G.Rules P.alphabet h)
    (hk : 1 ≤ k) (ld : d ≤ k) (lb : b ≤ k) :
    Solvable P ↔ ∃ e : Assignment (frame P.rhs).Base P.unknowns,
      Reads P e ∧ Retains P hk e := by
  constructor
  · intro s
    obtain ⟨e,r,g⟩ := simultaneous s
    exact ⟨e,read_of_win r,g k hk⟩
  · rintro ⟨e,r,p⟩
    obtain ⟨σ,q⟩ := pack_above (F := frame P.rhs) (K := P.alphabet) (h := h) e
      (fun x => components roots cl hk ld lb e p x)
    exact ⟨σ,realize r σ q⟩

theorem condition (roots : Roots P G h) (cl : G.Rules P.alphabet h) :
    LimitTest.Suffices P := by
  intro e r p
  have ld := Nat.le_max_left d b
  have hk := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans h ld)
  exact (exact_budget roots cl hk ld (Nat.le_max_right _ _)).mpr
    ⟨e,r,(LimitTest.universal_iff e).mp p _ hk⟩

end Matching.Ceiling
