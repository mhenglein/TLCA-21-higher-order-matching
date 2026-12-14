import GroupRepeat

/-! A solvable family with no stable tuple, even if the row budget
is increased. The extra argument only raises the type order. -/
namespace Matching.Group

open Rows CallDemand

def testRHS : Tm [] (U ⇒ Ty.atom 0) := .lam (.app (.var .vz) (.con 1))

def test (a : Ty) : Problem :=
  ⟨[B a],U ⇒ Ty.atom 0,.lam (.app (.app (.var (.vs .vz)) (.lam (.var .vz))) (.var .vz)),testRHS⟩

abbrev world := frame testRHS
abbrev goal := Code.app (.atom 0) (.var 0) (.con 1)
abbrev mark : world.Value U := (world.view U).up (fun _ => some (.var 0))

variable {a : Ty} {k : Nat} {r : 1 ≤ k}

theorem witness (a : Ty) : Solvable (test a) := by
  let t : Tm [] (B a) := .lam (.lam (.app (.var .vz) (.con 1)))
  exact ⟨push t empty,conv_iff.mpr rfl⟩

theorem dark :
    (fun y => mark (mark y)) = world.denote (.lam (.con 0) : Tm [] U) := by
  funext y i
  change world.clip (fun n => Frame.combine (.atom 0) (some (.var 0))
    (world.read (mark y) n)) i = world.clip (fun _ => some (.con 0)) i
  have first (z : Code) (e : world.read (mark y) i.val = some z) :
      ∃ w, z = Code.app (.atom 0) (.var 0) w := by
    have p := ((world.clipped (fun n => Frame.combine (.atom 0) (some (.var 0)) (world.read y n)) i.val z).mp e).2.1
    change Frame.combine (.atom 0) (some (.var 0)) (world.read y i.val) = _ at p
    cases t : world.read y i.val with
    | none => rw [t] at p; cases p
    | some w => rw [t] at p; cases p; exact ⟨w,rfl⟩
  have no : Code.con 0 ∉ world.pool := by decide
  unfold Frame.clip
  cases e : world.read (mark y) i.val with
  | none => simp [e,Frame.combine,no]
  | some z =>
    obtain ⟨w,rfl⟩ := first _ e
    have m : Code.app (.atom 0) (.var 0) (.app (.atom 0) (.var 0) w) ∉ world.pool := by
      change _ ∉ [.lam goal,goal,.var 0,.con 1]
      simp
    simp [e,Frame.combine,m,no]

theorem only_constants {w : World world.Base k} {u : Ty} {v : Fin w.n → world.Value u} {q : Bool}
    (p : Der (test a).alphabet world.interp k w u v q)
    (z : ∀ b x, ¬ w.given b x) (b : q = false ∨ ∃ i, u = .atom i) :
    ∃ j, u = .atom j ∧ ∃ i, v = fun _ => world.interp u i := by
  induction p with
  | @var _ t x g => exact (z t x g).elim
  | @con _ t i y =>
    have m : ∃ j, t = .atom j := by
      simp [Allowed,Problem.alphabet,test,testRHS,symbols] at y
      rcases y with ⟨y,_⟩|⟨j,_⟩
      · exact ⟨0,y⟩
      · exact j
    obtain ⟨j,t⟩ := m
    exact ⟨j,t,i,rfl⟩
  | app _ _ ih _ =>
    obtain ⟨_,e,_⟩ := ih z (Or.inl rfl)
    cases e
  | base _ ih => exact ih z (Or.inl rfl)
  | lam => rcases b with b|⟨_,b⟩ <;> cases b

theorem loses {v : world.Value (B a)} (p : Pass (test a).alphabet world.interp r (B a) v) :
    ¬ Reads (test a) (extend (replace world a v) world.env) := by
  let idA := world.denote (ident a)
  let spareU := world.denote (.lam (.con 0) : Tm [] U)
  have u : Pass (test a).alphabet world.interp r (a ⇒ a) idA :=
    passes_named (K := (test a).alphabet) ⟨ident a,trivial,rfl⟩ _
  have y : Pass (test a).alphabet world.interp r U spareU :=
    passes_named (K := (test a).alphabet) ⟨(.lam (.con 0) : Tm [] U),Or.inr ⟨0,rfl,rfl⟩,rfl⟩ _
  have bound := pass_ap (pass_ap p u) y
  have eq : ∃ i, v idA spareU = world.interp (.atom 0) i := by
    obtain ⟨_,_,i,g⟩ := only_constants (a := a) bound (fun _ _ t => False.elim t)
      (Or.inr ⟨_,rfl⟩)
    exact ⟨i,congrFun g (0 : Fin 1)⟩
  intro hit
  change (world.read (v idA (fun y => mark (mark y))) 1).map Code.lam = some (.lam goal) at hit
  obtain ⟨i,m⟩ := eq
  rw [dark,m] at hit
  obtain ⟨b,s,t⟩ := Option.map_eq_some_iff.mp hit
  have q := ((world.clipped (fun _ => some (.con i)) 1 b).mp s).2.1
  cases q
  cases t

theorem spoiled {e : Tuple (test a)} (fit : 3 ≤ k) (p : Retains (test a) r e) :
    ∃ g : Tuple (test a), Retains (test a) r g ∧
      Agrees (test a) (d := 3) (by decide) e g ∧ ¬ Reads (test a) g := by
  have t := p (.vz (a := B a))
  refine ⟨_,?_,?_,loses t⟩
  · intro b j
    cases j with
    | vz => exact replace_pass t
    | vs i => cases i
  · intro b j
    cases j with
    | vz => exact replace_same (enter (decrease (hk := (by decide : 1 ≤ 3)) fit t))
    | vs i => cases i

theorem unstable {e : Tuple (test a)} (p : Retains (test a) (one (test a)) e) :
    ¬ Stable (test a) e := by
  obtain ⟨g,t,x,n⟩ := spoiled (fits _) p
  exact fun y => n (y g t x)

theorem not_enough (a : Ty) : ¬ Criterion (test a) := by
  intro c
  obtain ⟨e,x,p⟩ := (exact_budget c).mp (witness a)
  obtain ⟨_,y,z⟩ := c e x p
  exact unstable y z

end Matching.Group
