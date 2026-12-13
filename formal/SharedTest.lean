import Shared

/-! The test on g is necessary even to realize the identity.
    Observe one bit at the output atom. No assumption is made that
    arbitrary higher-order truth tables come from terms. -/
namespace Matching.Shared
open Cellular Sections Switch

variable {d : Ty} {i : Nat} {g : Tm [] (H d i)} {r : Tm [] (A i)}

def box (d : Ty) (i : Nat) (v : Bool) : D (H d i) :=
  ⟨fun _ => v,run_real (.lam (.var (.vs .vz)) : Tm [A i] (H d i))
    (add (a := A i) ⟨v,.bit _ _⟩ nil)⟩

theorem bounds (g : Tm [] (H d i)) (x : D (d ⇒ A i)) :
    Imp (run (read g) nil false) (run g nil x.val) ∧
    Imp (run g nil x.val) (run (read g) nil true) := by
  have k := (run_real g nil).self i
  let c (p : Bool) : D (d ⇒ A i) :=
    ⟨fun _ => p,run_real (.lam (.var (.vs .vz)) : Tm [A i] (d ⇒ A i))
      (add (a := A i) ⟨p,.bit _ _⟩ nil)⟩
  have l := k (c false) x (fun _ _ _ _ z => False.elim (Bool.false_ne_true z)) rfl
  have h := k x (c true) (fun _ _ _ _ _ => rfl) rfl
  unfold run at *
  rw [reading,reading]
  exact ⟨l,h⟩

/-- On constant first arguments there are just two ground inputs.
    A closed term can only select one of them or return a constant. -/
theorem flat (u : Tm [] (Op d i)) (c x : Bool) :
    run u nil (fun _ => c) (run u nil (fun _ => true) x) =
    run u nil (fun _ => c) (run u nil (fun _ => false) x) := by
  have p : Selects (I := Bool) (fun v => run u nil (fun _ => v false) (v true)) :=
    (run_real u nil).routed constants (fun v _ => v false) (fun _ _ => coordinates false)
      (fun v => v true) (coordinates true)
  rcases p with ⟨b,q⟩ | ⟨j,q⟩
  · exact (q (bits c (run u nil (fun _ => true) x))).trans
        (q (bits c (run u nil (fun _ => false) x))).symm
  · cases j
    · exact (q (bits c (run u nil (fun _ => true) x))).trans
        (q (bits c (run u nil (fun _ => false) x))).symm
    · have l : run u nil (fun _ => true) x = x := q (bits true x)
      have h : run u nil (fun _ => false) x = x := q (bits false x)
      rw [l,h]

theorem forced (u : Tm [] (Op d i)) (x : Bool)
    (hi : run u nil (run g nil) (run u nil (fun _ => true) x) = true)
    (lo : run u nil (run g nil) (run u nil (fun _ => false) x) = false) : passes g = true := by
  apply check_iff.mpr
  apply Switch.identity
  intro fail
  let c := run (read g) nil true
  let f := evalD g nil
  let b := box d i c
  have p : Le i (H d i) f.val b.val := fun y _ _ _ => (bounds g y).2
  have q : Le i (H d i) b.val f.val :=
    fun _ y _ _ s => (bounds g y).1 (fail rfl s)
  let arg (y : Bool) : D (A i) := ⟨y,.bit _ y⟩
  have k := (run_real u nil).self i
  have w : run u nil (fun _ => c) (run u nil (fun _ => true) x) = true :=
    k f b p (arg _) (arg _) (fun _ z => z) rfl hi
  have w := (flat u c x).symm.trans w
  exact Bool.false_ne_true (lo.symm.trans (k b f q (arg _) (arg _) (fun _ z => z) rfl w))

theorem necessary (h : Solvable (Focus.problem (twice g r) (ident (A i) []))) :
    passes g = true := by
  change ∃ σ : Sub [Op d i] [], Conv (sub σ (twice g r)) (ident (A i) []) at h
  obtain ⟨σ,e⟩ := h
  have p := e.semantic off (raw nil)
  rw [eval_sub] at p
  have z (x : Bool) : run (σ .vz) nil (run g nil) (run (σ .vz) nil (fun _ => x) (run r nil)) = x := by
    have t := congrFun p x
    simp only [twice,eval,extend,ident] at t
    rw [weaken _ _ g (raw nil),weaken _ _ r (raw nil)] at t
    exact t
  exact forced (σ .vz) (run r nil) (z true) (z false)

theorem identity_iff (g : Tm [] (H d i)) (r : Tm [] (A i)) :
    passes g = true ↔ Solvable (Focus.problem (twice g r) (ident (A i) [])) :=
  ⟨fun e => exact_range.mp (builds e r) _,necessary⟩

theorem section_iff (g : Tm [] (H d i)) (r : Tm [] (A i)) :
    passes g = true ↔ HasSection (twice g r) :=
  ⟨fun e => builds e r,fun h => necessary (exact_range.mp h _)⟩

theorem criterion (g : Tm [] (H d i)) (r : Tm [] (A i)) :
    passes g = true ↔ Universal (twice g r) :=
  (section_iff g r).trans exact_section

end Matching.Shared
