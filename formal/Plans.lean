import Rebuild

/-! A finite input check. Each unknown gets its own list of successful
    tests. All those lists together must force readback of the target. -/
namespace Matching.Demand
open Visibility
variable {F : Frame} {Γ : Ctx} {a : Ty} {k : Nat} {P : Problem}

abbrev Plan (F : Frame) (Γ : Ctx) := ∀ {a}, Var Γ a → List (Path F a)

def extendPlan (F : Frame) (l : List (Path F a)) (s : Plan F Γ) : Plan F (a :: Γ)
  | _, .vz => l
  | _, .vs i => s i

def plans (F : Frame) (k : Nat) : (Γ : Ctx) → List (Plan F Γ)
  | [] => [fun i => nomatch i]
  | a :: Γ => (lists (paths F a) k).flatMap (fun l =>
      (plans F k Γ).map (fun s => @extendPlan Γ a F l s))

def forEach (p : ∀ a, F.Value a → List (Path F a) → Bool) :
    {Γ : Ctx} → Assignment F.Base Γ → Plan F Γ → Bool
  | [], _, _ => true
  | a :: _, e, s => p a (e .vz) (s .vz) && forEach p (fun i => e (.vs i)) (fun i => s (.vs i))

theorem forEach_iff (p : ∀ a, F.Value a → List (Path F a) → Bool) (e : Assignment F.Base Γ)
    (s : Plan F Γ) : forEach p e s = true ↔ ∀ {a} (i : Var Γ a), p a (e i) (s i) = true := by
  induction Γ with
  | nil => exact ⟨fun _ _ i => (nomatch i),fun _ => rfl⟩
  | cons a Γ ih =>
    rw [forEach,Bool.and_eq_true,ih]
    exact ⟨fun h _ i => by cases i with
      | vz => exact h.1
      | vs j => exact h.2 j,
      fun h => ⟨h .vz,fun i => h (.vs i)⟩⟩

def checks (F : Frame) (k : Nat) (a : Ty) (x : F.Value a) (l : List (Path F a)) :=
  (l.all (access F a).2 && l.all (fun p => (see F a x p).isSome)) &&
    decide (costs (see F a x) l ≤ k)

def Fits (F : Frame) (k : Nat) (a : Ty) (x : F.Value a) (l : List (Path F a)) :=
  (∀ p ∈ l, Test F a p) ∧ Hits (see F a x) l ∧ costs (see F a x) l ≤ k

theorem fits_iff (x : F.Value a) (l : List (Path F a)) :
    checks F k a x l = true ↔ Fits F k a x l := by
  simp only [checks,Fits,Test,Hits,List.all_eq_true,Bool.and_eq_true,
    Option.isSome_iff_exists,decide_eq_true_eq,and_assoc]

theorem plans_cover (s : Plan F Γ) (e : Assignment F.Base Γ)
    (h : ∀ {a} (i : Var Γ a), Fits F k a (e i) (s i)) : @s ∈ plans F k Γ := by
  induction Γ with
  | nil =>
    apply List.mem_singleton.mpr
    funext _ i; cases i
  | cons a Γ ih =>
    have d := covers (paths F a) (s .vz) (Nat.le_trans (length_le (h .vz).2.1) (h .vz).2.2)
    have sub := ih (fun i => s (.vs i)) (fun i => e (.vs i)) (fun i => h (.vs i))
    refine List.mem_flatMap.mpr ⟨_,d,List.mem_map.mpr ⟨_,sub,?_⟩⟩
    funext _ i
    cases i <;> rfl

def agrees (F : Frame) : {Γ : Ctx} → Assignment F.Base Γ → Assignment F.Base Γ → Plan F Γ → Bool
  | [], _, _, _ => true
  | a :: _, e, f, s =>
    (s .vz).all (fun p => decide (see F a (f .vz) p = see F a (e .vz) p)) &&
    agrees F (fun i => e (.vs i)) (fun i => f (.vs i)) (fun i => s (.vs i))

def Pass (F : Frame) (e f : Assignment F.Base Γ) (s : Plan F Γ) :=
  ∀ {a} (i : Var Γ a), Same (see F a (e i)) (see F a (f i)) (s i)

theorem agrees_iff (e f : Assignment F.Base Γ) (s : Plan F Γ) :
    agrees F e f s = true ↔ Pass F e f s := by
  unfold Pass
  induction Γ with
  | nil => exact ⟨fun _ _ i => (nomatch i),fun _ => rfl⟩
  | cons a Γ ih =>
    rw [agrees,Bool.and_eq_true,List.all_eq_true,ih]
    constructor
    · intro h b i
      cases i with
      | vz => exact fun p m => of_decide_eq_true (h.1 p m)
      | vs j => exact h.2 j
    · exact fun h => ⟨fun p m => decide_eq_true (h .vz p m),fun j => h (.vs j)⟩

abbrev model (P : Problem) := frame P.rhs
abbrev Env (P : Problem) := Assignment (model P).Base P.unknowns

def read (P : Problem) (e : Env P) :=
  ((model P).view P.result).down (eval (model P).interp e P.lhs) 0

def Success (P : Problem) (e : Env P) := read P e = some (nf P.rhs)

def Supported (P : Problem) (k : Nat) :=
  ∀ e : Env P, Success P e → ∃ s : Plan (model P) P.unknowns,
    (∀ {a} (i : Var P.unknowns a), Fits (model P) k a (e i) (s i)) ∧
    ∀ f : Env P, Pass (model P) e f s → Success P f

def guard (P : Problem) (k : Nat) :=
  let F := model P
  let D := F.environments P.unknowns
  D.rows.all fun e =>
    !decide (read P e = some (nf P.rhs)) ||
      (plans F k P.unknowns).any fun s =>
        forEach (checks F k) e s &&
          D.rows.all (fun f => !agrees F e f s || decide (read P f = some (nf P.rhs)))

theorem guard_iff : guard P k = true ↔ Supported P k := by
  simp only [guard,Supported,Success,every,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true,forEach_iff,fits_iff,agrees_iff]
  constructor
  · intro h e p
    obtain ⟨s,_,fits,g⟩ := (h e).resolve_left (fun z => z p)
    exact ⟨s,fits,fun f m => (g f).resolve_left (fun z => z m)⟩
  · intro h e
    by_cases p : read P e = some (nf P.rhs)
    · obtain ⟨s,fits,g⟩ := h e p
      refine Or.inr ⟨s,plans_cover _ _ fits,fits,?_⟩
      intro f
      by_cases m : Pass (model P) e f s
      · exact Or.inr (g f m)
      · exact Or.inl m
    · exact Or.inl p

end Matching.Demand
