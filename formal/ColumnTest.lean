import Binders

/-!
A finite certificate using one test context. Check closure under abstraction
by pulling a proposed function column along all renamings, then applying it
to a variable of the test context. There is no assumed bound on the number
of binders in the terms covered by the certificate.
-/
namespace Matching.ColumnTest

variable {Γ Δ U : Ctx} {a b : Ty} {F : Frame} {K : Sig} {P : Problem}

/-- All positions of type a, including positions with repeated types. -/
def positions (a : Ty) : (Γ : Ctx) → List (Var Γ a)
  | [] => []
  | b :: Γ =>
    let rest := (positions a Γ).map (fun x => Var.vs (b := b) x)
    if h : a = b then (h.symm ▸ (Var.vz : Var (b :: Γ) b)) :: rest else rest

theorem positions_all (x : Var Γ a) : x ∈ positions a Γ := by
  induction x with
  | vz => simp [positions]
  | vs x ih =>
    simp only [positions]
    split
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,ih,rfl⟩)
    · exact List.mem_map.mpr ⟨x,ih,rfl⟩

def consRen (x : Var U a) (r : Ren Γ U) : Ren (a :: Γ) U
  | _, .vz => x
  | _, .vs y => r y

def maps (U : Ctx) : (Γ : Ctx) → List (Ren Γ U)
  | [] => [fun {_} x => nomatch x]
  | a :: Γ => (positions a U).flatMap fun x =>
      (maps U Γ).map fun r => @consRen Γ U a x r

theorem maps_all (ρ : Ren Γ U) : @ρ ∈ maps U Γ := by
  induction Γ with
  | nil =>
    apply List.mem_singleton.mpr
    funext _ x
    cases x
  | cons a Γ ih =>
    refine List.mem_flatMap.mpr ⟨ρ .vz,positions_all _,List.mem_map.mpr
      ⟨fun {_} x => ρ (.vs x),ih _,?_⟩⟩
    funext _ x
    cases x <;> rfl

abbrev Op (F : Frame) (U : Ctx) (a : Ty) := Assignment F.Base U → F.Value a
abbrev Family (F : Frame) (U : Ctx) := ∀ a, Op F U a → Bool

def testAt (f : Op F U (a ⇒ b)) (ρ : Ren U U) (x : Var U a) : Op F U b :=
  fun e => f (fun z => e (ρ z)) (e x)

def rules (L : Family F U) : Ty → Bool
  | .atom i => L (.atom i) (fun _ => F.interp (.atom i) 0)
  | .arr a b =>
    (F.functions U (a ⇒ b)).rows.all fun f =>
      (if L (a ⇒ b) f then
        (F.functions U a).rows.all fun x => !(L a x) || L b (fun e => f e (x e))
       else
        !((maps U U).all fun ρ => (positions a U).all fun x => L b (testAt f ρ x)))

def valid (P : Problem) (L : Family F U) : Bool :=
  (P.alphabet.all fun p => L p.1 (fun _ => F.interp p.1 p.2)) &&
  (P.palette.all fun a =>
    ((positions a U).all fun x => L a (fun e => e x)) && rules L a)

variable {L : Family F U}

theorem rule_at (cert : valid P L = true) (m : a ∈ P.palette) :
    ((positions a U).all fun x => L a (fun e => e x)) = true ∧ rules L a = true :=
  (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp cert).2 a m)

theorem variable_ok (cert : valid P L = true) (m : a ∈ P.palette) (x : Var U a) :
    L a (fun e => e x) = true :=
  List.all_eq_true.mp (rule_at cert m).1 x (positions_all x)

theorem constant_ok (cert : valid P L = true) (m : a ∈ P.palette)
    {i : Nat} (h : Allowed P.alphabet a i) :
    L a (fun _ => F.interp a i) = true := by
  rcases h with h | ⟨j,rfl,rfl⟩
  · exact List.all_eq_true.mp ((Bool.and_eq_true _ _).mp cert).1 (a,i) h
  · exact (rule_at cert m).2

theorem apply_ok (cert : valid P L = true) (m : (a ⇒ b) ∈ P.palette)
    (f : Op F U (a ⇒ b)) (x : Op F U a)
    (hf : L (a ⇒ b) f = true) (hx : L a x = true) :
    L b (fun e => f e (x e)) = true := by
  have q := (rule_at cert m).2
  rw [rules] at q
  have v := List.all_eq_true.mp q f (Table.covers _ _)
  rw [ite_eq_left hf] at v
  have p := List.all_eq_true.mp v x (Table.covers _ _)
  simpa only [hx,Bool.not_true,Bool.false_or] using p

theorem abstract_ok (cert : valid P L = true) (m : (a ⇒ b) ∈ P.palette)
    (f : Op F U (a ⇒ b))
    (g : ∀ (ρ : Ren U U) (x : Var U a), L b (testAt f ρ x) = true) :
    L (a ⇒ b) f = true := by
  have q := (rule_at cert m).2
  rw [rules] at q
  have v := List.all_eq_true.mp q f (Table.covers _ _)
  by_cases p : L (a ⇒ b) f = true
  · exact p
  · rw [ite_eq_right p,List.all_eq_true.mpr
      (fun ρ _ => List.all_eq_true.mpr (fun x _ => g ρ x))] at v
    contradiction

def Covered (L : Family F U) (t : Tm Γ a) :=
  ∀ ρ : Ren Γ U, L a (fun e => eval F.interp (fun z => e (ρ z)) t) = true

/-- A single context suffices for all lengths of syntax context. The
quantifier in Covered permits non-injective variable maps. -/
theorem fundamental (cert : valid P L = true) (t : Tm Γ a)
    (g : Uses P.alphabet t) (ctx : Γ ⊆ P.palette) :
    (Long t → a ∈ P.palette → Covered L t) ∧
    (Head t → Ty.atom a.result ∈ P.palette → a ∈ P.palette ∧ Covered L t) := by
  induction t with
  | var x =>
    have c : Covered L (.var x) := fun ρ => variable_ok cert (ctx x.mem) (ρ x)
    exact ⟨fun _ _ => c,fun _ _ => ⟨ctx x.mem,c⟩⟩
  | @con Γ a i =>
    have c : a ∈ P.palette → Covered L (.con i : Tm Γ a) :=
      fun m _ => constant_ok cert m g
    exact ⟨fun _ => c,fun _ r => ⟨palette_symbol g r,c (palette_symbol g r)⟩⟩
  | @lam a Γ b t ih =>
    constructor
    · intro l m ρ
      cases l with
      | lam lt =>
        have p := palette_closed m
        have sub : a :: Γ ⊆ P.palette := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | he
          · exact p.1
          · exact ctx he
        apply abstract_ok cert m
        intro τ x
        have z := (ih g sub).1 lt p.2 (consRen x (fun y => τ (ρ y)))
        unfold testAt
        simp only [eval]
        have eq : ∀ e : Assignment F.Base U,
            @extend _ _ _ (e x) (fun y => e (τ (ρ y))) =
              (fun _ y => e (consRen x (fun z => τ (ρ z)) y)) := by
          intro e
          funext _ y
          cases y <;> rfl
        simp only [eq]
        exact z
    · intro l
      cases l
  | @app Γ a b f s ihf ihs =>
    have k : Head (.app f s) → Ty.atom b.result ∈ P.palette →
        b ∈ P.palette ∧ Covered L (.app f s) := by
      intro l m
      cases l with
      | app hf hs =>
        obtain ⟨mf,qf⟩ := (ihf g.1 ctx).2 hf m
        have p := palette_closed mf
        have qs := (ihs g.2 ctx).1 hs p.1
        exact ⟨p.2,fun ρ => apply_ok cert mf _ _ (qf ρ) (qs ρ)⟩
    refine ⟨?_,k⟩
    intro l m
    cases l with
    | base h => exact (k h (result_mem m)).2

/-- A closed value must occur as a constant column. -/
def admitted (L : Family F U) : (Γ : Ctx) → Assignment F.Base Γ → Bool
  | [], _ => true
  | a :: Γ, e => L a (fun _ => e .vz) && admitted L Γ (fun y => e (.vs y))

theorem admitted_iff (e : Assignment F.Base Γ) :
    admitted L Γ e = true ↔ ∀ {a} (x : Var Γ a), L a (fun _ => e x) = true := by
  induction Γ with
  | nil =>
    constructor
    · intro _ a x
      cases x
    · intro _
      rfl
  | cons a Γ ih =>
    rw [admitted,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,p⟩ b x
      cases x with
      | vz => exact h
      | vs y => exact p y
    · intro h
      exact ⟨h .vz,fun y => h (.vs y)⟩

def feasible (P : Problem) (L : Family (frame P.rhs) U) : Bool :=
  let F := frame P.rhs
  (F.environments P.unknowns).rows.any fun e =>
    admitted L P.unknowns e &&
      (F.table P.result).eq (eval F.interp e P.lhs) (F.denote P.rhs)

theorem feasible_iff {L : Family (frame P.rhs) U} :
    feasible P L = true ↔ ∃ e : Assignment (frame P.rhs).Base P.unknowns,
      admitted L P.unknowns e = true ∧ compatible P e := by
  simp only [feasible, List.any_eq_true, Bool.and_eq_true, Table.correct]
  exact ⟨fun ⟨e,_,p⟩ => ⟨@e,p⟩,fun ⟨e,p⟩ => ⟨@e,Table.covers _ _,p⟩⟩

theorem required {L : Family (frame P.rhs) U} (cert : valid P L = true)
    (s : Solvable P) : feasible P L = true := by
  obtain ⟨n,hs⟩ := (eventually P).mp s
  obtain ⟨σ,sol,g⟩ := search_iff.mp hs
  apply feasible_iff.mpr
  refine ⟨@values _ (frame P.rhs) σ, (admitted_iff _).mpr ?_, (solves_iff_model P σ).mp sol⟩
  intro a x
  have m : a ∈ P.palette := List.mem_flatMap.mpr
    ⟨a,List.mem_append_left _ x.mem,Ty.mem_pieces a⟩
  have c := (fundamental cert (σ x) (g x).2.1 (by simp)).1 (g x).1 m
  let ρ : Ren [] U := fun x => nomatch x
  have q : ∀ e : Assignment (frame P.rhs).Base U,
      (fun _ (i : Var [] _) => e (ρ i)) = @(frame P.rhs).env [] := by
    intro e
    funext _ i
    cases i
  have z := c ρ
  simp only [q] at z
  exact z

theorem reject {L : Family (frame P.rhs) U} (cert : valid P L = true)
    (fail : feasible P L = false) : ¬ Solvable P := by
  intro sol
  have ok := required cert sol
  rw [fail] at ok
  contradiction

/-- A computable source of certificates. A family could also be supplied
directly, without terms, to the rejection theorem above. -/
def sample (F : Frame) (K : Sig) (U : Ctx) (h : Nat) : Family F U :=
  fun a f => (gen K h U a).any fun t =>
    (F.environments U).rows.all fun e => (F.table a).eq (eval F.interp e t) (f e)

theorem sample_iff {h : Nat} {f : Op F U a} :
    sample F K U h a f = true ↔
      ∃ t : Tm U a, t ∈ gen K h U a ∧ Saturation.behavior F t = f := by
  simp only [sample, List.any_eq_true, List.all_eq_true, Table.correct]
  constructor
  · rintro ⟨t,m,g⟩
    exact ⟨t,m,funext (fun e => g e (Table.covers _ _))⟩
  · rintro ⟨t,m,rfl⟩
    exact ⟨t,m,fun _ _ => rfl⟩

/-- A constant column can be closed with the spares, even if its
representative uses every variable of the test context. -/
theorem close {h : Nat} (e : Assignment F.Base Γ) (ok : admitted (sample F K U h) Γ e = true) :
    ∃ σ : Sub Γ [], ∀ {a} (x : Var Γ a), F.denote (σ x) = e x := by
  induction Γ with
  | nil =>
    refine ⟨empty,?_⟩
    intro _ x
    cases x
  | cons a Γ ih =>
    rw [admitted,Bool.and_eq_true] at ok
    obtain ⟨t,_,ht⟩ := sample_iff.mp ok.1
    obtain ⟨σ,g⟩ := ih (fun x => e (.vs x)) ok.2
    let δ : Sub U [] := fun _ => spare [] _
    refine ⟨push (sub δ t) σ,?_⟩
    intro b x
    cases x with
    | vz =>
      change F.denote (sub δ t) = e .vz
      unfold Frame.denote
      rw [eval_sub]
      exact congrFun ht _
    | vs y => exact g y

theorem witness {h : Nat} (hit : feasible P (sample (frame P.rhs) P.alphabet U h) = true) :
    Solvable P := by
  obtain ⟨e,p,q⟩ := feasible_iff.mp hit
  obtain ⟨σ,hs⟩ := close e p
  have eq : @values _ (frame P.rhs) σ = @e := by
    funext _ x
    exact hs x
  refine ⟨σ,(solves_iff_model _ _).mpr ?_⟩
  rw [eq]
  exact q

def stage (P : Problem) (U : Ctx) (h : Nat) : Option Bool :=
  let L := sample (frame P.rhs) P.alphabet U h
  if feasible P L then some true
  else if valid P L then some false else none

theorem verdict {h : Nat} {r : Bool} (p : stage P U h = some r) :
    r = true ↔ Solvable P := by
  unfold stage at p
  dsimp only at p
  split at p
  · next e => cases p; exact iff_of_true rfl (witness e)
  · next e =>
    split at p
    · next cert =>
      cases p
      exact iff_of_false (by decide) (fun s => e (required cert s))
    · contradiction

theorem total_at {h : Nat} (cert : valid P (sample (frame P.rhs) P.alphabet U h) = true) :
    stage P U h ≠ none := by
  simp only [stage,cert]
  split <;> simp

end Matching.ColumnTest
