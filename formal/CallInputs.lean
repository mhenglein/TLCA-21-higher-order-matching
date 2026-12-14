import CallLimit

/-! Apply the source argument to any list of successful calls. The
original argument columns may vary between rows. No representability
assumption on those argument values is used to open the functions. -/
namespace Matching.CallSource

open Rows CallDemand

variable {F : Frame} {K : Sig} {Γ : Ctx} {a b : Ty} {k n : Nat} {hk : n ≤ k}
  {e : Env F n Γ} {H : Columns F n} {c : Letters n}

def stack : Ty → Ctx → Ctx
  | .atom _, Γ => Γ
  | .arr a b, Γ => stack b (a :: Γ)

def assign (F : Frame) : (a : Ty) → (Fin n → Query F a) →
    {Γ : Ctx} → Env F n Γ → Env F n (stack a Γ)
  | .atom _, _, _, e => e
  | .arr _ b, q, _, e =>
    assign F b (fun i => (q i).2) (fun i => extend (q i).1 (e i))

def slot (F : Frame) : (a : Ty) → Query F a → Nat
  | .atom _, p => p
  | .arr _ b, p => slot F b p.2

def inputs (F : Frame) : (a : Ty) → (Fin n → Query F a) → Columns F n
  | .atom _, _ => fun _ _ => False
  | .arr a b, q => fun t v =>
    (∃ r : t = a, (r ▸ v : Fin n → F.Value a) = fun i => (q i).1) ∨
      inputs F b (fun i => (q i).2) t v

def Serviced (F : Frame) (K : Sig) (e : Env F n Γ)
    (a : Ty) (q : Fin n → Query F a) (c : Letters n) :=
  ∃ t : Tm Γ a, Uses K t ∧ ∀ i, ask F a (valuesAt F e t i) (q i) = some (c i)

theorem open_one {v : Fin n → F.Value (a ⇒ b)}
    (d : Der K F.interp k (grid F hk e) (a ⇒ b) v true) (x : Fin n → F.Value a) :
    Der K F.interp k (grid F hk (fun i => extend (x i) (e i))) b
      (fun i => v i (x i)) true := by
  cases d with
  | lam l =>
    apply reindex (z := grid F hk (fun i => extend (x i) (e i))) (l hk id x) id
    intro u w g
    cases g with
    | old z =>
      obtain ⟨i,eq⟩ := z
      exact ⟨.vs i,eq⟩
    | fresh => exact ⟨.vz,rfl⟩

theorem peel {v : Fin n → F.Value a} {q : Fin n → Query F a}
    (d : Der K F.interp k (grid F hk e) a v true)
    (old : Ready F H e)
    (cols : ∀ {t y}, inputs F a q t y → H t y)
    (ok : ∀ i, ask F a (v i) (q i) = some (c i))
    (no : ¬ Serviced F K e a q c) :
    Origin F K (atBudget hk) H (assign F a q e) (.atom a.result)
      (fun i => slot F a (q i)) c := by
  induction a generalizing Γ with
  | atom j =>
    exact origin old d ok no
  | arr a b _ ih =>
    apply ih (open_one d (fun i => (q i).1)) _ (fun h => cols (.inr h)) ok
    · rintro ⟨u,hu,z⟩
      exact no ⟨.lam u,hu,z⟩
    · intro t x
      cases x with
      | vz => exact .inl (cols (.inl ⟨rfl,rfl⟩))
      | vs j => exact old j

def initial (F : Frame) (n : Nat) : Env F n [] := fun _ => F.env

def Source (F : Frame) (K : Sig) (a : Ty) (q : Fin n → Query F a) (c : Letters n) :=
  Origin F K none (inputs F a q) (assign F a q (initial F n)) (.atom a.result)
    (fun i => slot F a (q i)) c

theorem from_calls {v : F.Value a} {q : Fin n → Query F a} (i : Fin n)
    (pass : ∀ k, ∀ g : 1 ≤ k, Pass K F.interp g a v)
    (ok : ∀ j, ask F a v (q j) = some (c j))
    (no : ¬ Serviced F K (initial F n) a q c) : Source F K a q c := by
  apply common i
  intro k hk
  have pos := Nat.le_trans (Nat.succ_le_of_lt i.isLt) hk
  have w : Der K F.interp k (grid F hk (initial F n)) a (fun _ => v) true :=
    reindex (z := grid F hk (initial F n)) (pass k (Nat.le_trans (Nat.succ_pos i.val) pos))
      (fun _ => (0 : Fin 1)) (fun {_ _} z => False.elim z)
  exact peel w (fun x => nomatch x) (fun z => z) ok no


/-- All and only the successful requests in a chosen plan. -/
def Exact (F : Frame) (K : Sig) {d : Nat} (h : 2 ≤ d) (a : Ty) (v : F.Value a)
    (R : Query F a → Prop) (q : Fin n → Query F a) (c : Letters n) :=
  (∀ i, R (q i) ∧ Valid F K h a (q i) ∧ ask F a v (q i) = some (c i)) ∧
  ∀ r, R r → Valid F K h a r → ∀ w, ask F a v r = some w → ∃ i, q i = r ∧ c i = w

theorem record {d : Nat} (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (v : F.Value a)
    (R : Query F a → Prop) :
    ∃ n ≤ (queries F a).length, ∃ q : Fin n → Query F a, ∃ c : Letters n,
      Exact F K h a v R q c := by
  classical
  let test := fun r => R r ∧ Valid F K h a r ∧ ∃ w, ask F a v r = some w
  let l := (queries F a).filter (fun r => decide (test r))
  have mem (r) : r ∈ l ↔ test r := by
    constructor
    · exact fun g => of_decide_eq_true (List.mem_filter.mp g).2
    · exact fun g => List.mem_filter.mpr ⟨listed g.2.1,decide_eq_true g⟩
  have ok (i : Fin l.length) : test (l.get i) := (mem _).mp (List.get_mem _ _)
  let c := fun i => Classical.choose (ok i).2.2
  refine ⟨l.length,List.length_filter_le _ _,l.get,c,
    fun i => ⟨(ok i).1,(ok i).2.1,Classical.choose_spec (ok i).2.2⟩,?_⟩
  intro r hr vr w e
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((mem r).mpr ⟨hr,vr,w,e⟩)
  exact ⟨i,rfl,Option.some.inj ((Classical.choose_spec (ok i).2.2).symm.trans e)⟩

variable {P : Problem} {v : Tuple P} {d : Nat} {h : 2 ≤ d}
  {D : Needs (frame P.rhs) P.unknowns}

theorem unmet (fix : Fixed P v) (plan : Plan P h v D) (x : Var P.unknowns a)
    (miss : ¬ Named (frame P.rhs) P.alphabet a (v x))
    {q : Fin n → Query (frame P.rhs) a}
    (l : Exact (frame P.rhs) P.alphabet h a (v x) (D x) q c) :
    ¬ Serviced (frame P.rhs) P.alphabet (initial _ n) a q c := by
  rintro ⟨t,u,g⟩
  apply miss
  apply locked fix plan x (v := (frame P.rhs).denote t) ⟨t,u,rfl⟩
  intro r hr vr w e
  obtain ⟨i,rfl,rfl⟩ := l.2 r hr vr w e
  exact g i

/-- No restriction on the number of atoms, slots or orders. -/
theorem forced (fix : Fixed P v) (plan : Plan P h v D) (x : Var P.unknowns a)
    (miss : ¬ Named (frame P.rhs) P.alphabet a (v x)) :
    ∃ n ≤ (queries (frame P.rhs) a).length, 0 < n ∧
      ∃ q : Fin n → Query (frame P.rhs) a, ∃ c : Letters n,
        Exact (frame P.rhs) P.alphabet h a (v x) (D x) q c ∧
        Source (frame P.rhs) P.alphabet a q c := by
  obtain ⟨n,b,q,c,l⟩ := record (frame P.rhs) P.alphabet h a (v x) (D x)
  have no := unmet fix plan x miss l
  have pos : 0 < n := by
    cases n with
    | zero => exact (no ⟨_,allowed_spare _ _ _,fun i => Fin.elim0 i⟩).elim
    | succ => exact Nat.succ_pos _
  exact ⟨n,b,pos,q,c,l,from_calls (v := v x) ⟨0,pos⟩
    (fun k hk => (LimitTest.universal_iff v).mp fix.1.2 k hk x) (fun i => (l.1 i).2.2) no⟩

end Matching.CallSource
