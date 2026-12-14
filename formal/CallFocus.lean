import CallTransmit

/-! Restrict positive tests to the occurrences of the target. In a
maximal tuple, every unnamed component fails against every closed
replacement at a test with the target's atom and slot at that occurrence. -/
namespace Matching.CallFocus

open Rows CallDemand CallCode LimitTest

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d} {a : Ty}
  {D : Closed} {Γ : Ctx} {P : Problem} {e g : Tuple P}

theorem term (t : Tm Γ a) (hu : Uses K t)
    (s r : Assignment F.Base Γ)
    (p : ∀ {b} (x : Var Γ b), CallCode.Rel D F K h b (s x) (r x)) :
    CallCode.Rel D F K h a (eval F.interp s t) (eval F.interp r t) := by
  let w : World F.Base d := ⟨2,h,fun b x => CallCode.Rel D F K h b (x 0) (x 1)⟩
  let u : Fin w.n → Assignment F.Base Γ := fun i {_} x => if i = (0 : Fin 2) then s x else r x
  have z : Der K F.interp d w a (fun i => eval F.interp (u i) t) true := by
    apply evaluate t hu u
    intro b x
    exact (reflect_reify K F.interp d b).2 w _
      ((reflect_reify K F.interp d b).1 w _ (.var (p x)))
  exact along z (0 : Fin 2) (1 : Fin 2) (fun q => q)

def target (P : Problem) := focus P.result.result 0 (nf P.rhs)

theorem read (r : Reads P e)
    (s : ∀ {b} (i : Var P.unknowns b),
      CallCode.Rel (target P) (frame P.rhs) P.alphabet h b (e i) (g i)) : Reads P g := by
  have u : Uses P.alphabet P.lhs := allowed_term (fun _ p => List.mem_append_left _ p)
  have v := term P.lhs u e g s
  exact (view (target P) (frame P.rhs) P.alphabet h P.result).1 _ _ v 0 _ Reach.here r

theorem locked (p : Fixed P e) (i : Var P.unknowns a)
    {v : (frame P.rhs).Value a} (nv : Named (frame P.rhs) P.alphabet a v)
    (sv : CallCode.Rel (target P) (frame P.rhs) P.alphabet h a (e i) v) :
    Named (frame P.rhs) P.alphabet a (e i) := by
  obtain ⟨r,at_i,other⟩ := change (F := frame P.rhs) e i v
  have ns : ∀ {b} (j : Var P.unknowns b), r j = e j ∨
      Named (frame P.rhs) P.alphabet b (r j) := by
    intro b j
    rcases other j with eq | ⟨rfl,rfl⟩
    · exact .inl eq
    · exact .inr (at_i.symm ▸ nv)
  have ur : Universal P r := by
    apply (universal_iff r).mpr
    intro k hk b j
    rcases ns j with eq | n
    · exact (congrArg (Pass P.alphabet (frame P.rhs).interp hk b) eq.symm).mp
        ((universal_iff e).mp p.1.2 k hk j)
    · exact passes_named n hk
  have rr : Reads P r := by
    apply read (h := h) p.1.1
    intro b j
    rcases other j with eq | ⟨rfl,rfl⟩
    · rw [eq]
      exact self _ (inside_of_universal p.1.2 h j)
    · rw [at_i]
      exact sv
  apply p.2 r ⟨rr,ur⟩ _ i (at_i.symm ▸ nv)
  intro b j old
  rcases ns j with eq | n
  · rwa [eq]
  · exact n

def Loss (D : Closed) (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (x y : F.Value a) :=
  ∃ q, Valid F K h a q ∧ ∃ c, D.test a.result (slot F a q) c ∧
    ask F a x q = some c ∧ ask F a y q ≠ some c

theorem loss {x y : F.Value a} (u : Inside F K h a x) (v : Inside F K h a y)
    (no : ¬ CallCode.Rel D F K h a x y) : Loss D F K h a x y := by
  apply Classical.byContradiction
  intro fail
  apply no
  apply CallCode.compare u v
  intro q w c z eq
  exact Classical.byContradiction fun ne => fail ⟨q,w,c,z,eq,ne⟩

theorem obstruction (bad : ¬ Suffices P) :
    ∃ e : Tuple P, Fixed P e ∧ ∃ a, ∃ i : Var P.unknowns a,
      ¬ Named (frame P.rhs) P.alphabet a (e i) ∧
      ∀ d, ∀ h : 2 ≤ d, ∀ t : Tm [] a, Uses P.alphabet t →
        Loss (target P) (frame P.rhs) P.alphabet h a (e i) ((frame P.rhs).denote t) := by
  obtain ⟨r,p,⟨a,i,n⟩,_⟩ := CallDemand.obstruction bad
  refine ⟨@r,p,a,i,n,?_⟩
  intro k hk t u
  exact loss (inside_of_universal p.1.2 hk i) (Ceiling.denoted u)
    (fun s => n (locked p i ⟨t,u,rfl⟩ s))

end Matching.CallFocus
