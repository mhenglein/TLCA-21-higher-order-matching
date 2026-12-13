import TargetAlphabet
import Reduction
import Leaf

/-! The input can be confined to the atoms of the result type and
    the types of rigid symbols in the long right side. -/
namespace Matching.TargetTypes
open PathWords Exposure TargetAlphabet

variable {Γ : Ctx} {a b : Ty} {K : Sig} {p : Paths} {i : Nat} {L : Nat → Prop}

def Within (L : Nat → Prop) : Ty → Prop
  | .atom i => L i
  | .arr a b => Within L a ∧ Within L b

def Over (L : Nat → Prop) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _,a,.var _ | _,a,.con _ => Within L a
  | _,b,.app f t => Within L b ∧ Over L f ∧ Over L t
  | _,_,@Tm.lam a _ b t => Within L (a ⇒ b) ∧ Over L t

def Stack (L : Nat → Prop) (Γ : Ctx) := ∀ a ∈ Γ, Within L a
def Names (L : Nat → Prop) (K : Sig) := ∀ k ∈ K, Within L k.1

def Input (L : Nat → Prop) (P : Problem) :=
  Stack L P.unknowns ∧ Within L P.result ∧ Over L P.lhs ∧ Over L P.rhs

def Target (L : Nat → Prop) (P : Problem) :=
  Within L P.result ∧ Names L (symbols (normal P.rhs))

theorem last (h : Within L a) : L a.result := by
  induction a with
  | atom => exact h
  | arr _ _ _ r => exact r h.2

theorem typed (h : Within L a) (e : Stack L Γ) : Stack L (a :: Γ) := by
  intro b k
  rcases List.mem_cons.mp k with rfl | m
  · exact h
  · exact e _ m

theorem parts (t : Tm Γ a) (e : Stack L Γ) (g : Names L K) (v : Clean K t) :
    (Long t → Within L a → Over L t) ∧
    (Head t → L a.result → Within L a ∧ Over L t) := by
  induction t with
  | var x => exact ⟨fun _ h => h,fun _ _ => ⟨e _ x.mem,e _ x.mem⟩⟩
  | @con Γ a j =>
    refine ⟨fun _ h => h,fun _ d => ?_⟩
    have k : Within L a := by
      rcases v (a,j) List.mem_cons_self with m | ⟨i,h,_⟩
      · exact g _ m
      · change a = .atom i at h; subst a; exact d
    exact ⟨k,k⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,fun k => nomatch k⟩
    intro l p
    cases l with
    | lam h => exact ⟨p,(ih (typed p.1 e) v).1 h p.2⟩
  | @app Γ a b f x l r =>
    have go : Head (.app f x) → L b.result → Within L b ∧ Over L (.app f x) := by
      intro h d
      cases h with
      | app m n =>
        have u : Clean K f := fun k z => v k (List.mem_append_left _ z)
        have w : Clean K x := fun k z => v k (List.mem_append_right _ z)
        obtain ⟨k,s⟩ := (l e u).2 m d
        exact ⟨k.2,k.2,s,(r e w).1 n k.1⟩
    refine ⟨?_,go⟩
    intro h k
    cases h with
    | base m => exact (go m (last k)).2

theorem from_target {P : Problem} (h : Target L P) : Over L (normal P.rhs) :=
  (parts (normal P.rhs) (fun _ m => nomatch m) h.2 (fun _ m => Or.inl m)).1 (correct _).2 h.1

theorem letter (t : Tm Γ a) (h : Over L t)
    (m : live (words a.result (code t)) i = true) : L i := by
  induction t with
  | @var _ _ _ | @con _ _ _ =>
    simp [code,words,live] at m
    subst i; exact last h
  | lam _ ih => exact ih h.2 m
  | @app Γ a b f x l r =>
    simp only [code,words,live,List.any_append,Bool.or_eq_true] at m
    rcases m with k | k
    · exact l h.2.1 k
    · obtain ⟨u,y,z⟩ := List.any_eq_true.mp k
      obtain ⟨s,d,rfl⟩ := List.mem_map.mp y
      rcases List.mem_cons.mp (List.contains_iff_mem.mp z) with e | e
      · exact e.symm ▸ last h.1
      · exact r h.2.2 (List.any_eq_true.mpr ⟨_,d,List.contains_iff_mem.mpr e⟩)

theorem target_live {P : Problem} (h : Target L P) (m : live (budget P) i = true) : L i := by
  apply letter _ (from_target h)
  rw [← (Tally.long_code _).1 (correct P.rhs).2,← (correct P.rhs).1.same_nf]
  exact m

theorem clear (t : Code) (j : Nat) (h : live (words j t) i = false) :
    j ≠ i ∧ Focus.clearBelow i t = true := by
  induction t generalizing j with
  | var | con => simp [words,live] at h; exact ⟨Ne.symm h,rfl⟩
  | lam _ l => exact l j h
  | app a f x l r =>
    simp only [words,live,List.any_append,Bool.or_eq_false_iff] at h
    have u := l j h.1
    have v : live (words a.result x) i = false := by
      apply Bool.eq_false_iff.mpr
      intro m
      obtain ⟨s,d,k⟩ := List.any_eq_true.mp m
      apply Bool.false_ne_true
      exact h.2.symm.trans (List.any_eq_true.mpr ⟨j :: s,List.mem_map.mpr ⟨_,d,rfl⟩,
        List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp k))⟩)
    have w := r _ v
    simp [Focus.clearBelow,u.1,u.2,w.1,w.2]

theorem retains {P : Problem} (h : Focus.can i P.rhs = false) : live (budget P) i = true := by
  cases e : live (budget P) i with
  | true => rfl
  | false =>
    have k := clear (i := i) (nf P.rhs) P.result.result e
    exact False.elim (Bool.false_ne_true (h.symm.trans (Focus.absent P.rhs k.1 k.2)))

theorem limited (a : Ty) (p : Paths) (h : live p a.result = true)
    (z : ∀ i, live p i = true → L i) : Within L (PathWords.trim p a) := by
  induction a generalizing p with
  | atom => exact z _ h
  | arr a b l r =>
    rw [arrow]
    split
    · next k => exact ⟨l _ k (fun i m => z i (active (PathWords.shrink _ _) m)),r _ h z⟩
    · exact r _ h z

def base (P : Problem) := Focus.residual (reduced P)

theorem context {P : Problem} (h : Target L P) : Stack L (base P).unknowns := by
  intro a m
  change a ∈ (Focus.remove P.rhs (P.unknowns.map (PathWords.trim (budget P)))).rest at m
  rw [Focus.stays] at m
  obtain ⟨z,k⟩ := List.mem_filter.mp m
  obtain ⟨b,e,rfl⟩ := List.mem_map.mp z
  rw [result,Bool.not_eq_true'] at k
  exact limited _ _ (retains (P := P) k) (fun _ u => target_live h u)

def restrict (P : Problem) := clean (base P)

theorem bound {P : Problem} (h : Target L P) : Input L (restrict P) := by
  let Q := base P
  let K := symbols (normal P.rhs)
  have k : Clean K (form K Q.lhs) := (characterized K Q.lhs).2.1
  have m : Long (form K Q.lhs) := (correct _).2
  exact ⟨context h,h.1,(parts _ (context h) h.2 k).1 m h.1,from_target h⟩

theorem equivalent (P : Problem) : Solvable (restrict P) ↔ Solvable P :=
  (TargetAlphabet.equivalent _).trans ((Focus.residual_iff _).trans (PathWords.equivalent _))

def LocalSolution (L : Nat → Prop) (P : Problem) :=
  ∃ σ : Candidate P, Solves P σ ∧ ∀ {a} (j : Var P.unknowns a), Long (σ j) ∧ Over L (σ j)

theorem local_iff {P : Problem} (g : Stack L P.unknowns) (h : Target L P) :
    LocalSolution L P ↔ Solvable P := by
  constructor
  · rintro ⟨σ,s,_⟩; exact ⟨σ,s⟩
  · rintro ⟨σ,s⟩
    refine ⟨_,on_answers σ s,?_⟩
    intro b j
    have m := (characterized (symbols (normal P.rhs)) (σ j)).2.1
    have l : Long (form (symbols (normal P.rhs)) (σ j)) := (correct _).2
    exact ⟨l,(parts (Γ := []) _ (fun _ z => nomatch z) h.2 m).1 l (g _ j.mem)⟩

theorem confined {P : Problem} (h : Target L P) :
    LocalSolution L (restrict P) ↔ Solvable P := by
  apply Iff.trans _ (equivalent P)
  apply local_iff (bound h).1
  refine ⟨h.1,?_⟩
  change Names L (symbols (normal (normal P.rhs)))
  rw [Exposure.fixed (correct _).2]
  exact h.2

theorem one_atom (i : Nat) (test : Problem → Bool)
    (h : ∀ P, Input (· = i) P → (test P = true ↔ LocalSolution (· = i) P)) (P : Problem)
    (m : Target (· = i) P) : test (restrict P) = true ↔ Solvable P :=
  (h _ (bound m)).trans (confined m)

end Matching.TargetTypes
