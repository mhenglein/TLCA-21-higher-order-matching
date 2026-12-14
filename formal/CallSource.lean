import CallCount

/-! Trace a non-representable list of successes through the actual
bounded derivation, keeping all the rows together. An added readback
probe has a representing variable and does not have to be a source. -/
namespace Matching.CallSource

open Rows

variable {F : Frame} {K : Sig} {Γ : Ctx} {a b : Ty} {k n : Nat} {hk : n ≤ k}

abbrev Env (F : Frame) (n : Nat) (Γ : Ctx) := Fin n → Assignment F.Base Γ
abbrev Letters (n : Nat) := Fin n → Code
abbrev Slots (n : Nat) := Fin n → Nat

def grid (F : Frame) (hk : n ≤ k) (e : Env F n Γ) : World F.Base k :=
  ⟨n,hk,fun a x => ∃ i : Var Γ a, x = fun j => e j i⟩

def valuesAt (F : Frame) (e : Env F n Γ) (u : Tm Γ a) :=
  fun i => eval F.interp (e i) u

def shows (F : Frame) (a : Ty) (p : Slots n) (v : Fin n → F.Value a) (c : Letters n) :=
  ∀ i, (F.view a).down (v i) (p i) = some (c i)

def Built (F : Frame) (K : Sig) (e : Env F n Γ) (a : Ty) (p : Slots n) (c : Letters n) :=
  ∃ u : Tm Γ a, Uses K u ∧ shows F a p (valuesAt F e u) c

def fresh (F : Frame) (a : Ty) (p : Slots n) : Fin n → F.Value a :=
  fun i => (F.view a).up (fun _ => some (.var (p i)))

def extendAt (F : Frame) (a : Ty) (p : Slots n) (e : Env F n Γ) : Env F n (a :: Γ) :=
  fun i => extend (fresh F a p i) (e i)

def Ready (F : Frame) (H : Columns F n) (e : Env F n Γ) :=
  ∀ {a} (x : Var Γ a), H a (fun i => e i x) ∨
    ∃ s : Fin n → Frame.PartialCode, ∀ i, e i x = (F.view a).up (s i)

/-- At one specified budget, or at every budget large enough to hold
the rows. The argument column itself stays fixed across budgets. -/
abbrev Budget (n : Nat) := Option {k : Nat // n ≤ k}

def atBudget (hk : n ≤ k) : Budget n := some ⟨k,hk⟩

def Admits (F : Frame) (K : Sig) (e : Env F n Γ) (a : Ty)
    (v : Fin n → F.Value a) : Budget n → Prop
  | some r => Der K F.interp r.val (grid F r.property e) a v true
  | none => ∀ k, ∀ hk : n ≤ k, Der K F.interp k (grid F hk e) a v true

/-- An actual variable column from the original list, applied to
arguments derivable together over this same context and row grid. -/
inductive Driven (F : Frame) (K : Sig) (lim : Budget n) (H : Columns F n) (e : Env F n Γ) :
    (a : Ty) → (Fin n → F.Value a) → Prop
  | head {a : Ty} (x : Var Γ a) (p : H a (fun i => e i x)) :
      Driven F K lim H e a (fun i => e i x)
  | app {a b : Ty} {f : Fin n → F.Value (a ⇒ b)} {x : Fin n → F.Value a}
      (pf : Driven F K lim H e (a ⇒ b) f)
      (px : Admits F K e a x lim) :
      Driven F K lim H e b (fun i => f i (x i))

/-- A single path through all the codes. Lambda steps extend the
actual context. At the end there is no common term for these replies. -/
inductive Origin (F : Frame) (K : Sig) (lim : Budget n) (H : Columns F n) :
    {Γ : Ctx} → Env F n Γ → Ty → Slots n → Letters n → Prop
  | stop {Γ : Ctx} {e : Env F n Γ} {p : Slots n} {c : Letters n} {j : Nat}
      {v : Fin n → F.Value (.atom j)}
      (head : Driven F K lim H e (.atom j) v) (got : shows F (.atom j) p v c)
      (no : ¬ Built F K e (.atom j) p c) : Origin F K lim H e (.atom j) p c
  | left {Γ : Ctx} {e : Env F n Γ} {p : Slots n} {c w : Letters n} {a b : Ty}
      (z : Origin F K lim H e (a ⇒ b) p c) : Origin F K lim H e b p (fun i => .app a (c i) (w i))
  | right {Γ : Ctx} {e : Env F n Γ} {p : Slots n} {c w : Letters n} {a b : Ty}
      (z : Origin F K lim H e a p w) : Origin F K lim H e b p (fun i => .app a (c i) (w i))
  | body {Γ : Ctx} {e : Env F n Γ} {p : Slots n} {c : Letters n} {a b : Ty}
      (z : Origin F K lim H (extendAt F a p e) b (fun i => p i + 1) c) :
      Origin F K lim H e (a ⇒ b) p (fun i => .lam (c i))

def Written (p : Slots n) (s : Fin n → Frame.PartialCode) (c : Letters n) :=
  ∀ i, s i (p i) = some (c i)

def Prefix (F : Frame) (K : Sig) (e : Env F n Γ) (a : Ty) (p : Slots n) (c : Letters n) :=
  ∃ t : Tm Γ a, Uses K t ∧ ∃ s : Fin n → Frame.PartialCode,
    (∀ i, valuesAt F e t i = (F.view a).up (s i)) ∧ Written p s c

def Head (F : Frame) (K : Sig) (hk : n ≤ k) (H : Columns F n) (e : Env F n Γ)
    (p : Slots n) (a : Ty) (v : Fin n → F.Value a) :=
  Driven F K (atBudget hk) H e a v ∨
    ∃ s : Fin n → Frame.PartialCode, (∀ i, v i = (F.view a).up (s i)) ∧
      ∀ c, Written p s c → Prefix F K e a p c ∨ Origin F K (atBudget hk) H e a p c

def Long (F : Frame) (K : Sig) (hk : n ≤ k) (H : Columns F n) (e : Env F n Γ)
    (p : Slots n) (a : Ty) (v : Fin n → F.Value a) :=
  ∀ c, shows F a p v c → Built F K e a p c ∨ Origin F K (atBudget hk) H e a p c

variable {H : Columns F n} {e : Env F n Γ} {p : Slots n}

theorem under (r : Ready F H e) (a : Ty) (p : Slots n) :
    Ready F H (extendAt F a p e) := by
  intro b x
  cases x with
  | vz => exact .inr ⟨fun i _ => some (.var (p i)),fun _ => rfl⟩
  | vs x => exact r x

theorem apply_head {f : Fin n → F.Value (a ⇒ b)} {x : Fin n → F.Value a}
    (g : Head F K hk H e p (a ⇒ b) f) (v : Long F K hk H e p a x)
    (d : Der K F.interp k (grid F hk e) a x true) :
    Head F K hk H e p b (fun i => f i (x i)) := by
  rcases g with o | ⟨s,y,r⟩
  · exact .inl (.app o d)
  let t := fun (i : Fin n) z => (F.view a).down (x i) z
  refine .inr ⟨fun i z => Frame.combine a (s i z) (t i z),?_,?_⟩
  · intro i
    exact congrArg (fun l : F.Value (a ⇒ b) => l (x i)) (y i)
  intro c m
  have pair (i : Fin n) : ∃ u w, s i (p i) = some u ∧ t i (p i) = some w ∧ c i = .app a u w := by
    have z : Frame.combine a (s i (p i)) (t i (p i)) = some (c i) := m i
    cases l : s i (p i) with
    | none => rw [l] at z; contradiction
    | some u =>
      cases l' : t i (p i) with
      | none => rw [l,l'] at z; contradiction
      | some w =>
        rw [l,l'] at z
        exact ⟨u,w,rfl,rfl,(Option.some.inj z).symm⟩
  let u := fun i => Classical.choose (pair i)
  let w := fun i => Classical.choose (Classical.choose_spec (pair i))
  have both (i : Fin n) : s i (p i) = some (u i) ∧ t i (p i) = some (w i) ∧
      c i = .app a (u i) (w i) := Classical.choose_spec (Classical.choose_spec (pair i))
  have eq : c = fun i => .app a (u i) (w i) := funext (fun i => (both i).2.2)
  rw [eq]
  rcases r u (fun i => (both i).1) with ⟨j,hj,z,jz,uz⟩ | no
  · rcases v w (fun i => (both i).2.1) with ⟨l,hl,wl⟩ | no
    · refine .inl ⟨.app j l,And.intro hj hl,
        fun i k => Frame.combine a (z i k) ((F.view a).down (valuesAt F e l i) k),?_,?_⟩
      · intro i
        change valuesAt F e j i (valuesAt F e l i) = _
        rw [jz]
        rfl
      · intro i
        change Frame.combine a (z i (p i)) ((F.view a).down (valuesAt F e l i) (p i)) = _
        rw [uz i,wl i]
        rfl
    · exact .inr (.right no)
  · exact .inr (.left no)


theorem atomic {j : Nat} {v : Fin n → F.Value (.atom j)}
    (g : Head F K hk H e p (.atom j) v) : Long F K hk H e p (.atom j) v := by
  intro c m
  rcases g with o | ⟨s,y,r⟩
  · by_cases w : Built F K e (.atom j) p c
    · exact .inl w
    · exact .inr (.stop o m w)
  have good (i : Fin n) : p i < F.limit ∧ s i (p i) = some (c i) ∧ c i ∈ F.pool := by
    apply (F.clipped _ _ _).mp
    have w := m i
    rw [y i] at w
    exact w
  rcases r c (fun i => (good i).2.1) with ⟨t,u,z,tz,cz⟩ | no
  · refine .inl ⟨t,u,?_⟩
    intro i
    rw [tz i]
    exact (F.clipped _ _ _).mpr ⟨(good i).1,cz i,(good i).2.2⟩
  · exact .inr no

theorem abstract_body {v : Fin n → F.Value (a ⇒ b)}
    (g : Long F K hk H (extendAt F a p e) (fun i => p i + 1) b
      (fun i => v i (fresh F a p i))) : Long F K hk H e p (a ⇒ b) v := by
  intro c m
  have body (i : Fin n) : ∃ w,
      (F.view b).down (v i (fresh F a p i)) (p i + 1) = some w ∧ Code.lam w = c i :=
    Option.map_eq_some_iff.mp (m i)
  let w := fun i => Classical.choose (body i)
  have ew : c = fun i => .lam (w i) :=
    funext fun i => (Classical.choose_spec (body i)).2.symm
  rw [ew]
  rcases g w (fun i => (Classical.choose_spec (body i)).1) with ⟨t,u,z⟩ | no
  · refine .inl ⟨.lam t,u,?_⟩
    intro i
    exact congrArg (Option.map Code.lam) (z i)
  · exact .inr (.body no)

/-- The whole judgement can be pulled to this fixed row grid.
Every lambda in the induction requires just one map premise, testing
the probes needed by that list of successes. -/
theorem follow {w : World F.Base k} {v : Fin w.n → F.Value a} {q : Bool}
    (d : Der K F.interp k w a v q) (hk : n ≤ k)
    (r : Fin n → Fin w.n) (g : Maps w (grid F hk e) r) (ready : Ready F H e) (p : Slots n) :
    (if q then Long F K hk H e p else Head F K hk H e p) a (fun i => v (r i)) := by
  induction d generalizing Γ p with
  | var hx =>
    obtain ⟨x,eq⟩ := g hx
    apply (congrArg (Head F K hk H e p _) eq.symm).mp
    rcases ready x with h | ⟨s,y⟩
    · exact .inl (.head x h)
    · exact .inr ⟨s,y,fun _ z => .inl ⟨.var x,trivial,s,y,z⟩⟩
  | @con _ a i u =>
    exact Or.inr ⟨fun _ _ => some (.con i),fun _ => rfl,
      fun _ z => .inl ⟨.con i,u,fun _ _ => some (.con i),fun _ => rfl,z⟩⟩
  | app _ x ihf ihx =>
    exact apply_head (ihf r g ready p) (ihx r g ready p) (reindex (z := grid F hk e) x r g)
  | base _ ih => exact atomic (ih r g ready p)
  | @lam w a b f _ ih =>
    apply abstract_body
    apply ih hk r (fresh F a p) id _ (under ready a p) (fun i => p i + 1)
    intro b y hy
    cases hy with
    | old z =>
      obtain ⟨x,eq⟩ := g z
      exact ⟨.vs x,eq⟩
    | fresh => exact ⟨.vz,rfl⟩

theorem origin {v : Fin n → F.Value a} {c : Letters n}
    (r : Ready F H e) (d : Der K F.interp k (grid F hk e) a v true)
    (m : shows F a p v c) (no : ¬ Built F K e a p c) :
    Origin F K (atBudget hk) H e a p c :=
  (follow d hk id (fun {_ _} x => x) r p c m).resolve_left no

end Matching.CallSource
