import Depend

/-! Three calls. Every pair fits width one. The triple needs width two. -/
namespace Matching.CloudPilot21
open Examples Counting Live

def call (i : Nat) : Tm [Y] A :=
  let f : Tm [R,Y] D := if i = 3 then .lam (.con 0) else .lam (.var .vz)
  .app (.var .vz) (.lam (.app (.con i : Tm _ D) (.app (.var .vz) f)))

def goal (i : Nat) : Tm [] A :=
  .app (.con i : Tm _ D) (if i = 3 then .con 0 else .app (.con i : Tm _ D) (.con 0))

def fork (s t : Tm Γ A) : Tm Γ A := .app (.app (.con 4) s) t

def pair (i j : Nat) : Problem :=
  ⟨[Y],A,fork (call i) (call j),fork (goal i) (goal j)⟩

def joint : Problem :=
  ⟨[Y],A,fork (call 1) (fork (call 2) (call 3)),
    fork (goal 1) (fork (goal 2) (goal 3))⟩

def twice : Tm [] Y :=
  .lam (.app (.var .vz) (.lam (.app (.var (.vs .vz)) (.lam (.con 0)))))

def localAt (i : Nat) : Tm [] Y :=
  .lam (.app (.var .vz) (.lam (.app (.var .vz) (.app (.con i : Tm _ D) (.con 0)))))

def merged : Tm [] Y :=
  .lam (.app (.var .vz) (.lam (.app (.var .vz)
    (.app (.var (.vs .vz)) (.lam (.con 0))))))

def Fits (P : Problem) (u : Tm [] Y) (n : Nat) :=
  P.unknowns = [Y] ∧ Long u ∧ narrow n u = true ∧
    ∃ σ : Candidate P, Solves P σ ∧ ∀ i : Var P.unknowns Y, σ i = u

theorem witnesses :
    Fits (pair 1 2) twice 1 ∧ Fits (pair 1 3) (localAt 1) 1 ∧
    Fits (pair 2 3) (localAt 2) 1 ∧ Fits joint merged 2 := by
  refine ⟨⟨rfl,?_,rfl,push twice empty,check_iff.mp rfl,?_⟩,
    ⟨rfl,?_,rfl,push (localAt 1) empty,check_iff.mp rfl,?_⟩,
    ⟨rfl,?_,rfl,push (localAt 2) empty,check_iff.mp rfl,?_⟩,
    ⟨rfl,?_,rfl,push merged empty,check_iff.mp rfl,?_⟩⟩
  all_goals first
    | (intro i; change Var [Y] Y at i; cases i with
       | vz => rfl
       | vs i => cases i)
    | (unfold twice <;> repeat' constructor)
    | (unfold localAt <;> repeat' constructor)
    | (unfold merged <;> repeat' constructor)

theorem accept {P : Problem} {u : Tm [] Y} {n : Nat} (h : Fits P u n) :
    solve P n = true := by
  cases P with
  | mk Γ a t v =>
    obtain ⟨e,l,w,σ,s,p⟩ := h
    change Γ = [Y] at e
    subst Γ
    refine (exact_width _ _).mpr ⟨σ,s,?_⟩
    intro b i
    change Var [Y] b at i
    cases i with
    | vs i => cases i
    | vz =>
      exact Eq.mpr (congrArg (fun z => Long z ∧ narrow n z = true) (p .vz)) ⟨l,w⟩

def outer (i : Nat) : Assignment Tree (stack 0) :=
  extend (D := Tree) (a := H) (fun k n => unary i
    (k (if i = 3 then (fun _ _ => .con 0) else (fun v => v)) n)) reflectVars

def inner (i : Nat) : Assignment Tree (stack 1) :=
  extend (D := Tree) (a := D) (if i = 3 then (fun _ _ => .con 0) else (fun v => v)) (outer i)

/-- The first two demands force level zero. The third forces a level-one head
    once the rigid case is excluded. Both are free in the same body. -/
theorem conflict (t : Tm (stack 1) A) (l : Long t) (w : narrow 1 t = true)
    (p : read (inner 1) t = unary 1 (.con 0))
    (q : read (inner 2) t = unary 2 (.con 0))
    (r : read (inner 3) t = .con 0) : False := by
  have x : 0 ∈ refs t := by
    by_cases m : 0 ∈ refs t
    · exact m
    exfalso
    have e := Recall.ignore t (inner 1) (inner 2) 0 (by decide) (by
      intro a i h
      cases i with
      | vz => rfl
      | vs i =>
        cases i with
        | vs i => cases i
        | vz => exact False.elim ((by decide : ¬(0 ≠ 0 ∨ Ground.charge H = 0)) h)) m
    have bad := p.symm.trans ((congrFun e 0).trans q)
    cases bad
  have y : 1 ∈ refs t := by
    rcases split_long l with ⟨_,_,h⟩ | ⟨_,_,rfl⟩ | ⟨i,_,_,rfl⟩
    · rw [const_only h r] at p
      cases p
    · cases r
    · cases i with
      | vz => exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
      | vs i => cases i with | vs i => cases i
  have s : [0,1] ⊆ active t := by
    intro i h
    apply Live.mem.mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> assumption
  have b : 2 ≤ width t := (show ([0,1] : List Nat).Nodup by decide).length_le_of_subset s
  exact (by decide : ¬(2 ≤ 1)) (Nat.le_trans b (Live.root w))

theorem reject : solve joint 1 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨σ,s,d⟩ := (exact_width _ _).mp h
  have l : Long (σ (a := Y) .vz) := (d .vz).1
  have w : narrow 1 (σ (a := Y) .vz) = true := (d .vz).2
  let run := fun i => eval rigid reflectVars (σ (a := Y) .vz) (outer i .vz) 0
  have e : binary 4 (run 1) (binary 4 (run 2) (run 3)) =
      binary 4 (unary 1 (unary 1 (.con 0)))
        (binary 4 (unary 2 (unary 2 (.con 0))) (unary 3 (.con 0))) := Conv.same_nf s
  unfold run at e
  generalize eq : σ (a := Y) .vz = u at l w e
  cases l with
  | lam l =>
    rename_i t
    have p : read (outer 1) t = unary 1 (unary 1 (.con 0)) :=
      (Code.app.inj (Code.app.inj e).2.1).2.2
    have q : read (outer 2) t = unary 2 (unary 2 (.con 0)) :=
      (Code.app.inj (Code.app.inj (Code.app.inj e).2.2).2.1).2.2
    have r : read (outer 3) t = unary 3 (.con 0) :=
      (Code.app.inj (Code.app.inj e).2.2).2.2
    rcases split_long (j := 0) l with ⟨_,_,a⟩ | ⟨v,b,rfl⟩ | ⟨i,_⟩
    · have z := (const_root a (outer 1)).trans (const_root a (outer 2)).symm
      rw [p,q] at z
      cases z
    · cases b with
      | lam b =>
        simp only [narrow,Bool.and_eq_true] at w
        exact conflict _ b w.2.2.2.2 (Code.app.inj p).2.2
          (Code.app.inj q).2.2 (Code.app.inj r).2.2
    · cases i with | vs i => cases i

theorem separation :
    solve (pair 1 2) 1 = true ∧ solve (pair 1 3) 1 = true ∧
    solve (pair 2 3) 1 = true ∧ solve joint 1 = false ∧ solve joint 2 = true := by
  obtain ⟨a,b,c,d⟩ := witnesses
  exact ⟨accept a,accept b,accept c,reject,accept d⟩

end Matching.CloudPilot21
