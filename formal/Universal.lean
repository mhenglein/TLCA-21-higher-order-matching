import Parameter
import Probe

/-! For a fixed right side r and a finite set K of typed constants,
    test whether factoring r through any closed t avoiding K forces
    t to have a left inverse. The test is exact when the common
    source of r and t is an atom. -/
namespace Matching.Parameter
open Factor
variable {a b c : Ty}

theorem through (t : Tm [] (a ⇒ b)) (r : Tm [] (a ⇒ c)) :
    Solvable (task t r) ↔ ∃ g : Tm [] (b ⇒ c), Conv (comp g t) r := by
  rw [factor]
  constructor
  · rintro ⟨σ,k,e⟩
    rw [empty_unique σ vars,sub_id] at e
    exact ⟨k,e⟩
  · rintro ⟨k,e⟩
    exact ⟨vars,k,by rw [sub_id]; exact e⟩

theorem evaluates (C : Constants Tree) (g : Tm [] (b ⇒ c)) (f : Tm [] (a ⇒ b))
    (x : Obj a) : den C (comp g f) x = den C g (den C f x) := by
  simp only [den,comp,eval,eval_ren,extend,shift]

theorem sufficient {t u : Tm [] a} (e : den rigid t = den rigid u) : Conv t u := by
  apply conv_iff.mpr
  unfold den at e
  rw [nf,nf,e]

theorem expose (s : Key) {t : Tm [] (a ⇒ b)} {r : Tm [] (a ⇒ c)}
    (fresh : s ∉ symbols t) (e : Solvable (task t r)) :
    Solvable (task t (abstractOne s r)) := by
  obtain ⟨g,m⟩ := (through t r).mp e
  refine (through t _).mpr ⟨abstractOne s g,sufficient ?_⟩
  funext x v
  have h : den (assign s v) (comp g t) = den (assign s v) r :=
    m.semantic _ reflectVars
  have f : den (assign s v) t = den rigid t := unchanged _ _ _ fresh _
  have q := congrFun h x
  rw [evaluates,f] at q
  rw [evaluates,at_arg,at_arg]
  exact q

def applyKey (s : Key) (c : Ty) : Tm [] ((s.1 ⇒ c) ⇒ c) :=
  .lam (.app (.var .vz) (.con s.2))

theorem specialize (s : Key) (r : Tm [] (a ⇒ c)) :
    Conv (comp (applyKey s c) (abstractOne s r)) r := by
  apply sufficient
  funext x
  rw [evaluates]
  change den rigid (abstractOne s r) x (rigid s.1 s.2) = _
  rw [at_arg]
  have h : set rigid s (rigid s.1 s.2) = rigid := by
    funext d n
    by_cases m : s.1 = d
    · subst d
      by_cases p : s.2 = n
      · subst n; simp only [set,↓reduceDIte,↓reduceIte]
      · simp only [set,↓reduceDIte,ite_eq_right p]
    · exact dite_eq_right m
  rw [h]

def domains : Sig → Ty → Ty
  | [], c => c
  | s :: K, c => domains K (s.1 ⇒ c)

def abstractAll : (K : Sig) → {c : Ty} → Tm [] (a ⇒ c) → Tm [] (a ⇒ domains K c)
  | [], _, r => r
  | s :: K, _, r => abstractAll K (abstractOne s r)

def Avoid {Γ : Ctx} (K : Sig) (t : Tm Γ a) := ∀ k ∈ K, k ∉ symbols t

theorem remain (K : Sig) (r : Tm [] (a ⇒ c)) {k : Key}
    (m : k ∈ symbols (abstractAll K r)) : k ∈ symbols r ∧ k ∉ K := by
  induction K generalizing c with
  | nil => exact ⟨m,by simp⟩
  | cons s K ih =>
    obtain ⟨l,u⟩ := ih (abstractOne s r) m
    rw [abstractOne,symbols,symbols,symbols,symbols,List.append_nil] at l
    obtain ⟨q,v⟩ := retained _ _ _ _ l
    exact ⟨q,fun h => (List.mem_cons.mp h).elim v u⟩

theorem avoids (K : Sig) (r : Tm [] (a ⇒ c)) : Avoid K (abstractAll K r) :=
  fun _ m h => (remain K r h).2 m

theorem preserving (K : Sig) {t : Tm [] (a ⇒ b)} (h : Avoid K t) (r : Tm [] (a ⇒ c)) :
    Solvable (task t r) ↔ Solvable (task t (abstractAll K r)) := by
  induction K generalizing c with
  | nil => exact Iff.rfl
  | cons s K ih =>
    refine Iff.trans ?_ (ih (fun k m => h k (List.mem_cons_of_mem _ m)) (abstractOne s r))
    exact ⟨expose s (h s List.mem_cons_self),fun e => combine e _ (specialize s r)⟩

def Transfers (K : Sig) (r : Tm [] (a ⇒ c)) :=
  ∀ (b : Ty) (t : Tm [] (a ⇒ b)), Avoid K t →
    (Solvable (task t r) ↔ Solvable (Factor.decoder t))

theorem criterion (K : Sig) (r : Tm [] (a ⇒ c)) :
    Solvable (Factor.decoder (abstractAll K r)) ↔ Transfers K r := by
  constructor
  · intro h b t m
    obtain ⟨k,q⟩ := (decoded _).mp h
    exact ⟨fun s => combine ((preserving K m r).mp s) k q,invert⟩
  · intro h
    have m := avoids K r
    apply (h _ _ m).mp
    apply (preserving K m r).mpr
    apply (through _ _).mpr
    refine ⟨ident _ [],sufficient ?_⟩
    funext x
    rw [evaluates]; rfl

def decideAll (K : Sig) {i : Nat} (r : Tm [] (.atom i ⇒ c)) :=
  Probe.inverse _ (abstractAll K r)

theorem decision {i : Nat} (K : Sig) (r : Tm [] (.atom i ⇒ c)) :
    decideAll K r = true ↔ Transfers K r :=
  (Probe.inverse_iff _).trans (criterion K r)

end Matching.Parameter
