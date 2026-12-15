import CallReplies

/-! A finite overestimate of the replies required by the original-argument trace.
All arguments of functional type are tested on full remaining argument tables.
An inadmissible query may overcount but cannot hide a required reply. -/
namespace Matching.CallDemand

open Rows

variable {Γ : Ctx} {F : Frame} {K : Sig} {a b : Ty} {P : Problem} {d : Nat} {h : 2 ≤ d}

def queries (F : Frame) : (a : Ty) → List (Query F a)
  | .atom _ => List.range F.limit
  | .arr a b => (F.table a).rows.flatMap fun x => (queries F b).map fun q => (x,q)

theorem listed {q : Query F a} (v : Valid F K h a q) : q ∈ queries F a := by
  induction a with
  | atom => exact List.mem_range.mpr v
  | arr a b _ ih =>
    exact List.mem_flatMap.mpr ⟨q.1,(F.table a).covers _,List.mem_map.mpr ⟨q.2,ih v.2,rfl⟩⟩

abbrev Mark (Γ : Ctx) := ∀ {a}, Var Γ a → Bool

def lift (u : Mark Γ) : Mark (a :: Γ)
  | _, .vz => false
  | _, .vs i => u i

def cost (F : Frame) : {Γ : Ctx} → {a : Ty} → Mark Γ → Tm Γ a → Nat
  | _, _, u, .var i => if u i then 1 else 0
  | _, _, _, .con _ => 0
  | _, _, u, .lam t => cost F (lift u) t
  | _, _, u, .app (a := b) f s =>
    let n := cost F u s
    cost F u f + (if n = 0 then 0 else (queries F b).length * n)

def log (F : Frame) : {Γ : Ctx} → {a : Ty} → Mark Γ → Assignment F.Base Γ →
    Tm Γ a → Query F a → List Code
  | _, a, u, e, .var i, q => if u i then (ask F a (e i) q).toList else []
  | _, _, _, _, .con _, _ => []
  | _, _, u, e, .lam t, q => log F (lift u) (extend q.1 e) t q.2
  | _, _, u, e, .app (a := b) f s, q =>
    log F u e f (eval F.interp e s,q) ++
      (if cost F u s = 0 then [] else (queries F b).flatMap (log F u e s))

theorem sum_bound {X : Type} (l : List X) (f : X → List Code) (n : Nat)
    (m : ∀ x, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ n]
    exact Nat.add_le_add (m x) ih

theorem log_bound (F : Frame) (u : Mark Γ) (e : Assignment F.Base Γ) (t : Tm Γ a)
    (q : Query F a) : (log F u e t q).length ≤ cost F u t := by
  induction t with
  | var i =>
    rw [log,cost]
    split
    · cases ask F _ (e i) q <;> simp
    · exact Nat.le_refl _
  | con => exact Nat.le_refl _
  | lam _ ih => exact ih (lift u) (extend q.1 e) q.2
  | app f s ihf ihs =>
    rw [log,cost,List.length_append]
    apply Nat.add_le_add (ihf u e _)
    by_cases z : cost F u s = 0
    · simp [z]
    · simp only [z,ite_false]
      exact sum_bound _ _ _ (ihs u e)

theorem from_log {e : Assignment F.Base Γ} (he : InModel F K h e) (u : Mark Γ)
    (t : Tm Γ a) (hu : Uses K t) (q : Query F a) (v : Valid F K h a q)
    {D : Needs F Γ} (m : ∀ {b} (i : Var Γ b) (r : Query F b) c,
      ask F b (e i) r = some c → (u i = true → c ∈ log F u e t q) → D i r) :
    Trace F K h D e t q := by
  induction t with
  | var i =>
    cases w : ask F _ (e i) q with
    | none => exact .skip w
    | some c =>
      apply Trace.var
      exact m i q c w (fun p => by simp [log,p,w])
  | con => exact .con
  | lam t ih =>
    apply Trace.lam
    apply ih (model_extend he v.1) (lift u) hu q.2 v.2
    intro b i r c p z
    cases i with
    | vz => trivial
    | vs j => exact m j r c p z
  | app f s ihf ihs =>
    apply Trace.app (original (model_eval he (t := s) hu.2) _ q)
    · intro x hx vx
      subst x
      apply ihf he u hu.1 _ ⟨vx,v⟩
      intro b i r c p z
      exact m i r c p (fun k => List.mem_append_left _ (z k))
    · intro r _ vr
      apply ihs he u hu.2 r vr
      intro b i r' c p z
      apply m i r' c p
      intro k
      rw [log]
      apply List.mem_append_right
      split
      · next zero =>
        have bd := log_bound F u e s r
        rw [zero] at bd
        have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bd)
        have no := z k
        rw [eq] at no
        cases no
      · exact List.mem_flatMap.mpr ⟨r,listed vr,z k⟩


theorem different {l : List Code} {c w : Code}
    (ne : c ≠ w) (x : c ∈ l) (y : w ∈ l) : 2 ≤ l.length := by
  cases l with
  | nil => cases x
  | cons u l =>
    cases l with
    | nil =>
      simp at x y
      exact (ne (x.trans y.symm)).elim
    | cons => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

def calls (P : Problem) (u : Mark P.unknowns) (e : Tuple P) :=
  log (frame P.rhs) u e P.lhs (start (frame P.rhs) P.result 0)

/-- The executable computation does not need proof search for admissible arguments. -/
theorem required (pl : Plain (frame P.rhs)) {e : Tuple P} (fix : Fixed P e)
    (u : Mark P.unknowns) (i : Var P.unknowns a) (sel : u i = true)
    (n : ¬ Named (frame P.rhs) P.alphabet a (e i)) :
    ∃ c w, c ≠ w ∧ c ∈ calls P u e ∧ w ∈ calls P u e := by
  let F := frame P.rhs
  let D : Needs F P.unknowns := fun {b} x r => u x = true →
    ∀ c, ask F b (e x) r = some c → c ∈ calls P u e
  have h : 2 ≤ 2 := Nat.le_refl _
  have v := (initial P.alphabet h (F := F) (a := P.result)
    (x := eval F.interp e P.lhs) fix.1.1).1
  have plan : Plan P h e D := by
    apply from_log (inside_of_universal fix.1.2 h) u P.lhs
      (allowed_term (fun _ p => List.mem_append_left _ p)) _ v
    intro b x r c eq g k w ew
    have sw : c = w := Option.some.inj (eq.symm.trans ew)
    exact sw ▸ g k
  obtain ⟨c,w,ne,⟨_,dc,_,ec⟩,⟨_,dw,_,ew⟩⟩ := two_replies pl fix plan i n
  exact ⟨c,w,ne,dc sel c ec,dw sel w ew⟩

theorem count (pl : Plain (frame P.rhs)) {e : Tuple P} (fix : Fixed P e)
    (u : Mark P.unknowns) (i : Var P.unknowns a) (sel : u i = true)
    (n : ¬ Named (frame P.rhs) P.alphabet a (e i)) :
    2 ≤ cost (frame P.rhs) u P.lhs := by
  obtain ⟨_,_,ne,p,q⟩ := required pl fix u i sel n
  exact Nat.le_trans (different ne p q) (log_bound _ _ _ _ _)

end Matching.CallDemand
