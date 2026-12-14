import ScanLimitDivergeProgram

namespace Matching.Scan.Limit

/-- Record equality on each individual demand inside the packed target frame. -/
def Matches (m : HOM.Matching)
    (e : Assignment (frame (compile m).rhs).Base (compile m).unknowns) :=
  let F := frame (compile m).rhs
  ∀ r ∈ m.equations, eval F.interp e (item r).input = F.denote (item r).goal

theorem model_budget (m : HOM.Matching) (h : Full m) (b : Nat) (hb : 1 ≤ b) :
    ∃ e : Assignment (frame (compile m).rhs).Base (compile m).unknowns,
      Matches m e ∧ Rows.Retains (compile m) hb e := by
  let P := compile m
  let F := frame P.rhs
  obtain ⟨k,⟨L⟩⟩ := Packing.layout P b
  have u := Packing.valid_seed L
  obtain ⟨v,g,d⟩ := h (F.Base 0) (model_tab F) k _ F.interp (model_ok u)
  refine ⟨extend v (noneEnv (F.Base 0)),?_,?_⟩
  · have z : @Frame.env F [] = @noneEnv (F.Base 0) := by funext _ i; cases i
    intro r a
    change _ = eval F.interp F.env (item r).goal
    rw [z]
    exact d r a
  · intro a x
    change Var [Kind m] a at x
    cases x with
    | vz =>
      have ha : Kind m ∈ P.palette := List.mem_flatMap.mpr
        ⟨_,List.mem_append_left _ List.mem_cons_self,Ty.mem_pieces _⟩
      let w : Packing.Block P b := ⟨Rows.root _ hb,fun f => False.elim f⟩
      have y := (model_holds (Packing.seed L) P (Kind m) (mono_one _) (fun _ => v)).mpr g
      exact (Packing.lifted L _ ha (fun _ => v)).mp y w
    | vs i => cases i

theorem model_fixed (m : HOM.Matching) (h : Full m) :
    ∃ e : Assignment (frame (compile m).rhs).Base (compile m).unknowns,
      Matches m e ∧ LimitTest.Universal (compile m) e := by
  let P := compile m
  let T := (frame P.rhs).environments P.unknowns
  let R := fun (n : Nat) (e : Assignment (frame P.rhs).Base P.unknowns) =>
    Matches m e ∧ Rows.Retains P (Nat.succ_pos n) e
  have dec : ∀ n j, n ≤ j → ∀ e, R j e → R n e :=
    fun _ _ l _ p => ⟨p.1,fun x => Rows.decrease (Nat.succ_le_succ l) (p.2 x)⟩
  have each (n : Nat) : ∃ e ∈ T.rows, R n e := by
    obtain ⟨e,z⟩ := model_budget m h _ (Nat.succ_pos n)
    exact ⟨@e,T.covers _,z⟩
  obtain ⟨e,_,v⟩ := LimitTest.fixed T.rows R dec each
  refine ⟨@e,(v 0).1,(LimitTest.universal_iff e).mpr ?_⟩
  intro b hb a x
  exact Rows.decrease (Nat.le_succ b) ((v b).2 x)

end Matching.Scan.Limit
