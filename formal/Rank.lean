import Decide

/-!
A sufficient input criterion for bounding the number of surrounding binders.
The rank of an atom pays for new lambdas when an applied head passes
control to one of its arguments. Null-cost cycles are allowed.
-/
namespace Matching

def Ty.arity : Ty → Nat
  | .atom _ => 0
  | .arr _ b => b.arity + 1

def Ty.pieces : Ty → List Ty
  | .atom i => [.atom i]
  | .arr a b => (a ⇒ b) :: (a.pieces ++ b.pieces)

variable {Γ T : Ctx} {a b : Ty} {K : Sig} {n : Nat}

theorem Ty.mem_pieces (a : Ty) : a ∈ a.pieces := by
  cases a <;> exact List.mem_cons_self

theorem Ty.pieces_closed {t u : Ty} (h : u ∈ t.pieces) : u.pieces ⊆ t.pieces := by
  induction t with
  | atom i =>
    have : u = .atom i := List.mem_singleton.mp h
    subst u; exact fun _ p => p
  | arr a b ih ih' =>
    rcases List.mem_cons.mp h with rfl | h
    · exact fun _ p => p
    rcases List.mem_append.mp h with p | p
    · exact fun _ v => List.mem_cons_of_mem _ (List.mem_append_left _ (ih p v))
    · exact fun _ v => List.mem_cons_of_mem _ (List.mem_append_right _ (ih' p v))

def Problem.palette (P : Problem) :=
  (P.unknowns ++ P.alphabet.map Prod.fst).flatMap Ty.pieces

def problemMenu (P : Problem) (n : Nat) : Menu :=
  let T := P.palette
  let rec contexts : Nat → List Ctx
    | 0 => [[]]
    | m+1 => [] :: (contexts m).flatMap fun Γ => T.map fun a => a :: Γ
  (contexts n).flatMap fun Γ => T.map fun a => (Γ,a)

theorem menu_mem {P : Problem} (types : Γ ⊆ P.palette) (len : Γ.length ≤ n)
    (goal : a ∈ P.palette) : (Γ,a) ∈ problemMenu P n := by
  apply List.mem_flatMap.mpr
  refine ⟨Γ,?_,List.mem_map.mpr ⟨a,goal,rfl⟩⟩
  induction n generalizing Γ with
  | zero =>
    have : Γ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    subst Γ
    exact List.mem_cons_self
  | succ n ih =>
    cases Γ with
    | nil => exact List.mem_cons_self
    | cons b Γ =>
      have h := ih (Γ := Γ) (fun _ h => types (List.mem_cons_of_mem _ h))
        (Nat.le_of_succ_le_succ len)
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨Γ,h,List.mem_map.mpr ⟨b,types List.mem_cons_self,rfl⟩⟩)

theorem palette_closed {P : Problem} (h : (a ⇒ b) ∈ P.palette) :
    a ∈ P.palette ∧ b ∈ P.palette := by
  obtain ⟨t,m,k⟩ := List.mem_flatMap.mp h
  have q := Ty.pieces_closed k
  exact ⟨List.mem_flatMap.mpr ⟨t,m,q (List.mem_cons_of_mem _
    (List.mem_append_left _ a.mem_pieces))⟩,
    List.mem_flatMap.mpr ⟨t,m,q (List.mem_cons_of_mem _
    (List.mem_append_right _ b.mem_pieces))⟩⟩

theorem Var.mem (i : Var Γ a) : a ∈ Γ := by
  induction i with
  | vz => exact List.mem_cons_self
  | vs _ ih => exact List.mem_cons_of_mem _ ih

def LongOK (r : Nat → Nat) : Ty → Prop :=
  fun t => gate r true t
where
  gate (r : Nat → Nat) : Bool → Ty → Prop
    | _, .atom _ => True
    | true, .arr a b => gate r false a ∧ gate r true b
    | false, .arr a b => a.arity + r a.result ≤ r b.result ∧
        gate r true a ∧ gate r false b

def HeadOK (r : Nat → Nat) (a : Ty) := LongOK.gate r false a

def Ranked (P : Problem) (r : Nat → Nat) :=
  (∀ a ∈ P.unknowns, LongOK r a) ∧
  (∀ p ∈ P.alphabet, HeadOK r p.1)

def ContextOK (P : Problem) (r : Nat → Nat) (Γ : Ctx) :=
  Γ ⊆ P.palette ∧ ∀ a ∈ Γ, HeadOK r a

variable {P : Problem} {r : Nat → Nat}

theorem root_known {i : Nat} (ranked : Ranked P r)
    (h : Allowed P.alphabet a i) (base : Ty.atom a.result ∈ P.palette) :
    a ∈ P.palette ∧ HeadOK r a := by
  rcases h with h | ⟨j,rfl,_⟩
  · exact ⟨List.mem_flatMap.mpr ⟨a,List.mem_append_right _
      (List.mem_map.mpr ⟨(a,i),h,rfl⟩),a.mem_pieces⟩,ranked.2 _ h⟩
  · exact ⟨base,trivial⟩

theorem result_mem {a : Ty} (h : a ∈ P.palette) : Ty.atom a.result ∈ P.palette := by
  induction a with
  | atom => exact h
  | arr a b _ ih => exact ih (palette_closed h).2

theorem ranked_tree (ranked : Ranked P r) (t : Tm Γ a)
    (good : Uses P.alphabet t) (ctx : ContextOK P r Γ) :
    (Long t → LongOK r a → a ∈ P.palette →
      Γ.length + (a.arity + r a.result) ≤ n → Admitted (problemMenu P n) t) ∧
    (Head t → Ty.atom a.result ∈ P.palette → Γ.length + r a.result ≤ n →
      a ∈ P.palette ∧ HeadOK r a ∧ Admitted (problemMenu P n) t) := by
  induction t with
  | var x =>
    have mem := ctx.1 x.mem
    constructor
    · exact fun _ _ _ le => menu_mem ctx.1 (Nat.le_trans (Nat.le_add_right _ _) le) mem
    · exact fun _ _ le => ⟨mem,ctx.2 _ x.mem,
        menu_mem ctx.1 (Nat.le_trans (Nat.le_add_right _ _) le) mem⟩
  | con i =>
    constructor
    · exact fun _ _ mem le => menu_mem ctx.1 (Nat.le_trans (Nat.le_add_right _ _) le) mem
    · intro _ base le
      obtain ⟨mem,g⟩ := root_known ranked good base
      exact ⟨mem,g,menu_mem ctx.1 (Nat.le_trans (Nat.le_add_right _ _) le) mem⟩
  | @lam a Γ b t ih =>
    constructor
    · intro h g mem le
      cases h with
      | lam l =>
        obtain ⟨ma,mb⟩ := palette_closed mem
        have c : ContextOK P r (a :: Γ) := by
          constructor
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | h
            · exact ma
            · exact ctx.1 h
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | h
            · exact g.1
            · exact ctx.2 _ h
        refine ⟨menu_mem ctx.1 (Nat.le_trans (Nat.le_add_right _ _) le) mem,
          (ih good c).1 l g.2 mb ?_⟩
        simp only [List.length_cons,Ty.arity,Ty.result] at le ⊢
        omega
    · intro h; cases h
  | @app Γ a b f s ihf ihs =>
    have aux : Head (.app f s) → Ty.atom b.result ∈ P.palette →
        Γ.length + r b.result ≤ n →
        b ∈ P.palette ∧ HeadOK r b ∧ Admitted (problemMenu P n) (.app f s) := by
      intro h root le
      cases h with
      | app lf ls =>
        obtain ⟨mem,q,p⟩ := (ihf good.1 ctx).2 lf root le
        obtain ⟨ma,mb⟩ := palette_closed mem
        have d := Nat.le_trans (Nat.add_le_add_left q.1 Γ.length) le
        exact ⟨mb,q.2.2,menu_mem ctx.1 (Nat.le_trans (Nat.le_add_right _ _) le) mb,p,
          (ihs good.2 ctx).1 ls q.2.1 ma d⟩
    refine ⟨?_,aux⟩
    intro h _ mem le
    cases h with
    | base hf =>
      exact (aux hf (result_mem mem)
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) le)).2.2

def peak : List Nat → Nat
  | [] => 0
  | x :: xs => max x (peak xs)

theorem le_peak {m : Nat} {xs : List Nat} (h : m ∈ xs) : m ≤ peak xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def rankBound (P : Problem) (r : Nat → Nat) :=
  peak (P.unknowns.map fun a => a.arity + r a.result)

theorem ranked_covers (h : Ranked P r) (s : Solvable P) :
    AdmitsSolution P (problemMenu P (rankBound P r)) := by
  obtain ⟨n,hit⟩ := (eventually P).mp s
  obtain ⟨σ,e,g⟩ := search_iff.mp hit
  refine ⟨σ,e,?_⟩
  intro a x
  obtain ⟨l,k,_⟩ := g x
  have m : a ∈ P.palette := List.mem_flatMap.mpr
    ⟨a,List.mem_append_left _ x.mem,a.mem_pieces⟩
  have emptyOk : ContextOK P r [] := ⟨by simp,by simp⟩
  refine ⟨l,k,(ranked_tree h _ k emptyOk).1 l (h.1 a x.mem) m ?_⟩
  rw [List.length_nil,Nat.zero_add]
  exact le_peak (List.mem_map.mpr ⟨a,x.mem,rfl⟩)

def solveRanked (P : Problem) (r : Nat → Nat) :=
  solveIn P (problemMenu P (rankBound P r))

theorem solveRanked_iff (h : Ranked P r) : solveRanked P r = true ↔ Solvable P :=
  ⟨solveIn_sound,fun s => (solveIn_iff _ _).mpr (ranked_covers h s)⟩

theorem Ty.pos (a : Ty) : 1 ≤ a.order := by
  induction a with
  | atom => exact Nat.le_refl _
  | arr a b _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem Ty.flat (a : Ty) (h : a.order ≤ 1) : a.arity = 0 := by
  cases a with
  | atom => rfl
  | arr a b =>
    have k : a.order + 1 ≤ 1 := (Nat.max_le.mp h).1
    have p := a.pos
    omega

theorem low_rank (a : Ty) :
    (a.order ≤ 3 → LongOK (fun _ => 0) a) ∧
    (a.order ≤ 2 → HeadOK (fun _ => 0) a) := by
  induction a with
  | atom => exact ⟨fun _ => trivial,fun _ => trivial⟩
  | arr a b ha hb =>
    simp only [Ty.order,Nat.max_le]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨ha.2 (by omega), hb.1 k⟩
    · rintro ⟨h,k⟩
      have q := a.flat (by omega)
      exact ⟨by simp [q], ha.1 (by omega), hb.2 k⟩

def LowOrder (P : Problem) :=
  (∀ a ∈ P.unknowns, a.order ≤ 3) ∧
  (∀ p ∈ P.alphabet, p.1.order ≤ 2)

def solveLow (P : Problem) := solveRanked P (fun _ => 0)

theorem solveLow_iff (h : LowOrder P) : solveLow P = true ↔ Solvable P :=
  solveRanked_iff (r := fun _ => 0)
    ⟨fun a m => (low_rank _).1 (h.1 a m),fun p m => (low_rank _).2 (h.2 p m)⟩

end Matching
