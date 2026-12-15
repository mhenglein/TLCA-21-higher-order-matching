import Coordinates

namespace Matching.Ground

variable {a b : Ty} {Γ Δ : Ctx} {F : Frame}

def higher : Ctx → Ctx
  | [] => []
  | .atom _ :: Γ => higher Γ
  | t@(.arr _ _) :: Γ => t :: higher Γ

def includeFn : {Γ : Ctx} → Ren (higher Γ) Γ
  | .atom _ :: _, _, x => .vs (includeFn x)
  | .arr _ _ :: _, _, .vz => .vz
  | .arr _ _ :: _, _, .vs x => .vs (includeFn x)

def locate : {Γ : Ctx} → Var Γ (a ⇒ b) → Var (higher Γ) (a ⇒ b)
  | _ :: _, .vz => .vz
  | .atom _ :: Γ, .vs x => locate (Γ := Γ) x
  | .arr _ _ :: Γ, .vs x => .vs (locate (Γ := Γ) x)

theorem include_locate (x : Var Γ (a ⇒ b)) : includeFn (locate x) = x := by
  induction Γ with
  | nil => cases x
  | cons t Γ ih =>
    cases x with
    | vz => rfl
    | vs x => cases t <;> exact congrArg Var.vs (ih x)

theorem higher_subset (Γ : Ctx) : higher Γ ⊆ Γ := by
  induction Γ with
  | nil => exact fun _ h => h
  | cons t Γ ih =>
    cases t with
    | atom i => exact fun _ h => List.mem_cons_of_mem _ (ih h)
    | arr a b =>
      intro c m
      rcases List.mem_cons.mp m with rfl | p
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih p)

def tape (F : Frame) : {Γ : Ctx} → Assignment F.Base Γ → Tape F
  | [], _, _ => fun _ => none
  | .atom _ :: Γ, e, n =>
    if n = Γ.length then (show F.Base 0 from e .vz) else tape F (fun i => e (.vs i)) n
  | .arr _ _ :: _, e, n => tape F (fun i => e (.vs i)) n

theorem tape_at (e : Assignment F.Base Γ) {i : Nat} (x : Var Γ (.atom i)) :
    tape F e x.level = e x := by
  induction Γ with
  | nil => cases x
  | cons t Γ ih =>
    cases x with
    | vz => rw [Var.level,tape,ite_eq_left rfl]
    | vs x =>
      cases t with
      | atom i =>
        rw [Var.level,tape,ite_eq_right (Nat.ne_of_lt x.lt)]
        exact ih (fun i => e (.vs i)) x
      | arr => exact ih (fun i => e (.vs i)) x

theorem tape_same (e f : Assignment F.Base Γ) (S : List Nat)
    (h : ∀ {i} (x : Var Γ (.atom i)), x.level ∈ S → e x = f x) :
    Same S (tape F e) (tape F f) := by
  intro n m
  induction Γ with
  | nil => rfl
  | cons t Γ ih =>
    have eq := ih (fun i => e (.vs i)) (fun i => f (.vs i)) (fun x => h (.vs x))
    cases t with
    | arr => exact eq
    | atom i =>
      rw [tape,tape]
      by_cases p : n = Γ.length
      · rw [ite_eq_left p,ite_eq_left p]
        exact h .vz (by rw [p] at m; exact m)
      · rw [ite_eq_right p,ite_eq_right p]; exact eq

def plug (F : Frame) (Γ : Ctx) (d : Assignment F.Base (higher Γ)) (v : Tape F) :
    Assignment F.Base Γ
  | .atom _, i => v i.level
  | .arr _ _, i => d (locate i)

theorem plug_tame {d : Assignment F.Base (higher Γ)} (h : Aligned F d d)
    (i : Var Γ a) : Tame F a (fun v => plug F Γ d v i) := by
  cases a with
  | atom j => exact projection j _
  | arr => exact fixed_left (h (locate i))

theorem plug_self {d : Assignment F.Base (higher Γ)} (h : Aligned F d d)
    (v : Tape F) : Aligned F (plug F Γ d v) (plug F Γ d v) := by
  intro t i
  cases t with
  | atom => rfl
  | arr => exact h (locate i)

theorem plug_recover (e f : Assignment F.Base Γ)
    (h : ∀ {a b} (i : Var Γ (a ⇒ b)), e i = f i) :
    @plug F Γ (fun i => e (includeFn i)) (tape F f) = @f := by
  funext t i
  cases t with
  | atom => exact tape_at f i
  | arr =>
    change e (includeFn (locate i)) = f i
    rw [include_locate,h]

def slots (F : Frame) (Γ : Ctx) (a : Ty) :=
  (F.environments (higher Γ)).rows.length * capacity F a

/-- Pick a single small set of ground coordinates valid for every admissible
    assignment of the function variables of this open term. -/
theorem coordinates (F : Frame) (t : Tm Γ a) :
    ∃ S : List Nat, S.length ≤ slots F Γ a ∧
      ∀ e f : Assignment F.Base Γ, Aligned F e e →
      (∀ {b c} (i : Var Γ (b ⇒ c)), e i = f i) →
      (∀ {j} (i : Var Γ (.atom j)), i.level ∈ S → e i = f i) →
      Eqv F a (eval F.interp e t) (eval F.interp f t) := by
  let p := fun (d : Assignment F.Base (higher Γ)) (v w : Tape F) =>
    Aligned F d d → Eqv F a (eval F.interp (plug F Γ d v) t)
      (eval F.interp (plug F Γ d w) t)
  have each (d : Assignment F.Base (higher Γ)) : Depends (capacity F a) (p d) := by
    by_cases h : Aligned F d d
    · have z := tame_term F t (plug F Γ d) (fun i => plug_tame h i)
      obtain ⟨S,m,q⟩ := bounded z (fun v => itself F t _ _ (plug_self h v))
      exact ⟨S,m,fun v w j _ => q v w j⟩
    · exact ⟨[],Nat.zero_le _,fun _ _ _ y => False.elim (h y)⟩
  obtain ⟨S,m,q⟩ := collect (F.environments (higher Γ)).rows p _ (fun d _ => each d)
  refine ⟨S,m,?_⟩
  intro e f h g l
  have u := q _ _ (tape_same e f S l) (fun i => e (includeFn i))
    (Table.covers _ _) (fun i => h (includeFn i))
  rw [plug_recover e e (fun _ => rfl),plug_recover e f g] at u
  exact u

end Matching.Ground
