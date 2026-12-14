import ForkCombine

/-! Open the calls of a shortest failing list, preserving their common
context. A combining term may use every variable of this context,
including the arguments of the critical type. -/
namespace Matching.Fork

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {Γ : Ctx} {a : Ty} {d n j : Nat}
  {h : 2 ≤ d} {e : Env F n Γ} {v : Fin n → F.Value a}
  {s : Fin j → Fin n} {q : Fin j → Query F a} {c : Letters j}

theorem abstract_calls {u : Env F j Γ}
    (b : Built F K (assign F a q u) (.atom a.result)
      (fun i => CallCode.slot F a (q i)) c) : Serviced F K u a q c := by
  induction a generalizing Γ with
  | atom => exact b
  | arr _ _ _ ih =>
    obtain ⟨t,g,w⟩ := ih (q := fun i => (q i).2)
      (u := fun i => extend (q i).1 (u i)) b
    exact ⟨.lam t,g,w⟩

theorem open_calls {u : Env F j Γ} (q : Fin j → Query F a)
    (t : Tm Γ a) (g : Uses K t) :
    ∃ w : Tm (stack a Γ) (.atom a.result), Uses K w ∧
      ∀ i, valuesAt F (assign F a q u) w i =
        CallHead.ground F a (valuesAt F u t i) (q i) := by
  induction a generalizing Γ with
  | atom => exact ⟨t,g,fun _ => rfl⟩
  | arr a b _ ih =>
    obtain ⟨w,z,y⟩ := ih (fun i => (q i).2) (u := fun i => extend (q i).1 (u i))
      (.app (ren shift t) (.var .vz)) ⟨Samples.rename_uses t g _,trivial⟩
    refine ⟨w,z,fun i => (y i).trans ?_⟩
    simp only [valuesAt,eval,eval_ren,shift,extend,CallHead.ground]

theorem minimal (least : ∀ l, Missing F K h e a v l → j ≤ l)
    (ok : ∀ i, Valid F K h a (q i) ∧ ask F a (v (s i)) (q i) = some (c i))
    (no : ¬ Serviced F K (pull e s) a q c) :
    Minimal F K (assign F a q (pull e s)) a.result (fun i => CallCode.slot F a (q i)) c := by
  refine ⟨fun b => no (abstract_calls b),?_⟩
  intro x
  let l := (List.finRange j).erase x
  have lt : l.length < j := by
    have m := List.length_erase_of_mem (List.mem_finRange x)
    rw [List.length_finRange] at m
    have := x.isLt
    unfold l
    omega
  have meets : Serviced F K (pull e (fun i => s (l.get i))) a
      (fun i => q (l.get i)) (fun i => c (l.get i)) := by
    apply Classical.byContradiction
    intro p
    exact Nat.not_le_of_lt lt (least l.length ⟨_,_,_,fun i => ok (l.get i),p⟩)
  obtain ⟨t,u,g⟩ := meets
  obtain ⟨w,z,y⟩ := open_calls (u := pull e s) q t u
  refine ⟨w,z,?_⟩
  intro i ne
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp
    (show i ∈ l from (List.mem_erase_of_ne ne).mpr (List.mem_finRange _))
  rw [y,CallHead.at_slot]
  exact g k

def Uniform (F : Frame) (K : Sig) (e : Env F n Γ) (i : Nat) (p : Slots n)
    (c : Letters n) (x : Fin n → F.Base i) :=
  ∀ f : Tm Γ (Binary i), Uses K f → Preserves F e p c f x →
    (∀ j, valuesAt F e f j = (fun a _ => a)) ∨ (∀ j, valuesAt F e f j = (fun _ b => b))

theorem shortest (fit : 3 ≤ d) {H : Columns F n} (bad : Failure F K h H e a v)
    (least : ∀ l, Missing F K h e a v l → j ≤ l)
    (ok : ∀ i, Valid F K h a (q i) ∧ ask F a (v (s i)) (q i) = some (c i))
    (no : ¬ Serviced F K (pull e s) a q c) :
    Uniform F K (assign F a q (pull e s)) a.result (fun i => CallCode.slot F a (q i)) c
      (fun i => CallHead.ground F a (v (s i)) (q i)) := by
  have m : Model F K h (assign F a q (pull e s)) :=
    stacked (fun i => bad.1 (s i)) (fun i => (ok i).1)
  intro f u r
  refine uniform_projection fit m u
    (fun i => CallHead.inside_result (in_model bad (s i)) _ (ok i).1) ?_ r (minimal least ok no)
  intro i
  rw [CallHead.at_slot]
  exact (ok i).2

/-- The rows are the individual calls of one shortest failing list.
    They include two different calls on the same underlying assignment. -/
def Obstruction (P : Problem) (F : Frame) (h : 2 ≤ d) (A : Ty) (M : Nat) :=
  ∃ n ≤ M, ∃ Γ : Ctx, ∃ e : Env F n Γ, Fit P F h A e ∧
    ∃ a ∈ P.palette, Critical A a ∧ ∃ v, Failure F P.alphabet h (Marked F A n) e a v ∧
      ∃ j ≤ n * (queries F a).length, M < j ∧
        (∀ l, Missing F P.alphabet h e a v l → j ≤ l) ∧
        ∃ s : Fin j → Fin n, ∃ q : Fin j → Query F a, ∃ c : Letters j,
          (∀ i, Valid F P.alphabet h a (q i) ∧ ask F a (v (s i)) (q i) = some (c i)) ∧
          ¬ Serviced F P.alphabet (pull e s) a q c ∧
          (∃ x y, x ≠ y ∧ s x = s y ∧
            Separate F P.alphabet h a (v (s x)) (q x) (q y)) ∧
          Uniform F P.alphabet (assign F a q (pull e s)) a.result
            (fun i => CallCode.slot F a (q i)) c (fun i => CallHead.ground F a (v (s i)) (q i))

theorem strengthen {P : Problem} {A : Ty} {M : Nat} (fit : 3 ≤ d)
    (z : Escape P F h A M) : Obstruction P F h A M := by
  obtain ⟨n,hn,Γ,e,u,a,m,y,v,b,j,l,g,⟨s,q,c,ok,no⟩,least⟩ := z
  exact ⟨n,hn,Γ,e,u,a,m,y,v,b,j,l,g,least,s,q,c,ok,no,
    repeated b (Nat.lt_of_le_of_lt hn g) least ok no,shortest fit b least ok no⟩

theorem unbounded {P : Problem} (bad : ¬ LimitTest.Suffices P) :
    ∃ A ∈ P.unknowns, ∀ d, ∀ h : 2 ≤ d, 3 ≤ d → ∀ M,
      (queries (frame P.rhs) A).length ≤ M → Obstruction P (frame P.rhs) h A M := by
  obtain ⟨A,m,g⟩ := CallSource.unbounded bad
  exact ⟨A,m,fun d h fit M len => strengthen fit (g d h M len)⟩

end Matching.Fork
