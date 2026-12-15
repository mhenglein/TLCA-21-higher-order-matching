import FixedWordTarget

/-! # Recovering the original state tests from unary branches

The projection re-encodes every state, even on the outer call.
For a depth test this can lower the answer. A separate monotonicity
argument supplies the exact upper bound. -/
namespace HOM.Unary
open GroundConversion TypedSpines
variable {g : List Ty} {t : Ty} {L I : Type}

abbrev H := Ty.arr U .o
abbrev B := arrows [U,U,U]
abbrev F := arrows [B,U,U,U,U]
abbrev E := arrows [B,F]

def rest : List L → List Ty
  | [] => [F]
  | _ :: ls => E :: rest ls

abbrev X (ls : List L) := arrows (B :: rest ls)
abbrev Y (ls : List L) := unknown ls

theorem order_x (ls : List L) (ne : ls ≠ []) : order (X ls) = 6 := by
  have h (xs : List L) : order (arrows (rest xs)) ≤ 6 := by
    induction xs with
    | nil => change 5 ≤ 6; decide
    | cons i is ih => change max 6 _ ≤ 6; omega
  cases ls with
  | nil => contradiction
  | cons i is => change max 4 (max 6 (order (arrows (rest is)))) = 6; have := h is; omega

def enc : Term g (.arr D B) := stlc[fun d p q r => d (p a) (q a) (r a)]
def dec : Term g (.arr B D) := stlc[fun k x y z => k (fun u => x) (fun u => y) (fun u => z)]
def action : Term g (.arr A E) :=
  stlc[fun alloc k cb => alloc (dec k) (fun d => cb (enc d))]
def reader : Term g (.arr R F) := stlc[fun rd k => rd (dec k)]

def send (k : Val D) : Val B := fun p q r => k (p 0) (q 0) (r 0)
def take (k : Val B) : Val D := fun x y z => k (fun _ => x) (fun _ => y) (fun _ => z)
def act (u : Val A) : Val E := fun k cb => u (take k) (fun d => cb (send d))
def see (r : Val R) : Val F := fun k => r (take k)

theorem retract (d : Val D) : take (send d) = d := rfl

def projectRest : (ls : List L) → {g : List Ty} → Term g (.arr (arrows (rest ls)) (arrows (tail ls)))
  | [], _ => stlc[fun x r => x (reader r)]
  | _ :: ls, _ =>
    .lam (.lam (.app (projectRest ls) (.app (.var (.s .z)) (.app action (.var .z)))))

def project (ls : List L) : Term g (.arr (X ls) (Y ls)) :=
  .lam (.lam (.app (projectRest ls) (.app (.var (.s .z)) (.app enc (.var .z)))))

def old : (ls : List L) → (L → Val A) → Val R → Env (tail ls)
  | [], _, r => ext r emptyEnv
  | i :: ls, u, r => ext (u i) (old ls u r)

def new : (ls : List L) → (L → Val E) → Val F → Env (rest ls)
  | [], _, r => ext r emptyEnv
  | i :: ls, u, r => ext (u i) (new ls u r)

def test (ls : List L) (v : Val (Y ls)) (d : Val D) (u : L → Val A) (r : Val R) : Nat :=
  uncurry (tail ls) (v d) (old ls u r)

def probe (ls : List L) (v : Val (X ls)) (d : Val B) (u : L → Val E) (r : Val F) : Nat :=
  uncurry (rest ls) (v d) (new ls u r)

theorem project_rest (ls : List L) (x : Val (arrows (rest ls))) (u : L → Val A) (r : Val R)
    (e : Env g) :
    uncurry (tail ls) (ev (projectRest ls) e x) (old ls u r) =
    uncurry (rest ls) x (new ls (fun l => act (u l)) (see r)) := by
  induction ls generalizing g with
  | nil => rfl
  | cons i ls ih => exact ih (x (act (u i))) (ext (u i) (ext x e))

theorem project_test (ls : List L) (x : Val (X ls)) (d : Val D) (u : L → Val A) (r : Val R)
    (e : Env g) :
    test ls (ev (project ls) e x) d u r =
    probe ls x (send d) (fun l => act (u l)) (see r) :=
  project_rest ls (x (send d)) u r (ext d (ext x e))

theorem input_old (ls : List L) (q : Query L) :
    @Inputs.values _ (q.tailInputs ls) = @old L ls (fun i => ev (q.alloc i) emptyEnv) (ev q.reader emptyEnv) := by
  induction ls with
  | nil => rfl
  | cons i ls ih => exact congrArg (fun f : Env (tail ls) => @ext A _ (ev (q.alloc i) emptyEnv) f) ih

theorem holds (ls : List L) (v : Term [] (Y ls)) (q : Query L) :
    (q.row ls).Holds v ↔
    test ls (ev v emptyEnv) (ev q.root emptyEnv) (fun l => ev (q.alloc l) emptyEnv)
      (ev q.reader emptyEnv) = q.target.toNat := by
  rw [Row.holds_iff,Inputs.eval_apply]
  simp only [Query.row,Inputs.values,input_old]
  rfl


/-- Compare functions on related arguments. No monotonicity assumption
on arbitrary set-theoretic functions is needed. -/
def Below : (t : Ty) → Val t → Val t → Prop
  | .o, x, y => x ≤ y
  | .arr a b, f, h => ∀ x y, Below a x y → Below b (f x) (h y)

theorem term_below (v : Term g t) (e e' : Env g)
    (h : ∀ {a} (i : Var g a), Below a (e i) (e' i)) :
    Below t (ev v e) (ev v e') := by
  induction v with
  | var i => exact h i
  | a => exact Nat.le_refl _
  | c => exact fun _ _ e => Nat.succ_le_succ e
  | app _ _ l r => exact l e e' h _ _ (r e e' h)
  | lam _ ih =>
    intro x y p
    apply ih
    intro _ j
    cases j with
    | z => exact p
    | s j => exact h j

theorem tail_le (ls : List L) (x y : Val (arrows (rest ls))) (u u' : Val E) (r r' : Val F)
    (h : Below (arrows (rest ls)) x y) (a : Below E u u') (b : Below F r r') :
    uncurry (rest ls) x (new ls (fun _ => u) r) ≤
    uncurry (rest ls) y (new ls (fun _ => u') r') := by
  induction ls with
  | nil => exact h r r' b
  | cons _ _ ih => exact ih _ _ (h u u' a)

/-- A freshly encoded state uses each branch only at zero.
It can only lower the answer in a related computation. -/
theorem reencode {k k' : Val B} (h : Below B k k') : Below B (send (take k)) k' := by
  intro p p' a q q' b r r' c
  exact h (fun _ => p 0) p' (fun _ y _ => a 0 y (Nat.zero_le y))
    (fun _ => q 0) q' (fun _ y _ => b 0 y (Nat.zero_le y))
    (fun _ => r 0) r' (fun _ y _ => c 0 y (Nat.zero_le y))

def straight : Term g E := stlc[fun k cb => cb k botU botU botU botU]
def finish : Term g F := stlc[fun k o v u r => k identU identU identU]
def fire (i : Branch) : Term g (.arr H B) :=
  stlc[fun h p q r => h (meta!(i.get; p, q, r))]

def charge (f : Nat → Nat) := (f 0).succ
def accept (f : Nat → Nat) := if f 2 = 2 then 1 else 0

def depth (ls : List L) (v : Val (X ls)) (i : Branch) (h : Val H) :=
  probe ls v (ev (fire i) emptyEnv h) (fun _ => ev straight emptyEnv) (ev finish emptyEnv)

theorem depth_upper (ls : List L) (v : Term [] (X ls)) (i : Branch) :
    let q := Base.hm (L := L) i
    let w := ev v emptyEnv
    test ls (ev (project ls) emptyEnv w) (ev q.root emptyEnv)
      (fun l => ev (q.alloc l) emptyEnv) (ev q.reader emptyEnv) ≤ depth ls w i charge := by
  intro q w
  rw [project_test]
  have root : Below B (send (ev q.root emptyEnv)) (ev (fire i) emptyEnv charge) := by
    intro p p' a t t' b r r' c
    cases i
    · exact Nat.succ_le_succ (a 0 0 (Nat.le_refl _))
    · exact Nat.succ_le_succ (b 0 0 (Nat.le_refl _))
    · exact Nat.succ_le_succ (c 0 0 (Nat.le_refl _))
  have e : Below E (act (ev Base.stateAlloc emptyEnv)) (ev straight emptyEnv) := by
    intro k k' hk f f' hf
    have z : Below U (fun _ => 0) (fun _ => 0) := fun _ _ _ => Nat.le_refl _
    exact hf _ _ (reencode hk) _ _ z _ _ z _ _ z _ _ z
  have f : Below F (see (ev q.reader emptyEnv)) (ev finish emptyEnv) := by
    intro k k' hk _ _ _ _ _ _ _ _ _ _ _ _
    have z : Below U (fun _ => 0) id := fun _ y _ => Nat.zero_le y
    exact hk _ _ z _ _ z _ _ z
  have mono : Below (X ls) w w := term_below v emptyEnv emptyEnv (fun i => nomatch i)
  exact tail_le ls _ _ _ _ _ _ (mono _ _ root) e f


/-- The constant marker can only lower the old selector's cost. -/
def marker (ls : List L) (v : Val (Y ls)) :=
  test ls v (fun _ _ _ => (1 : Nat)) (fun _ => ev Base.stateAlloc emptyEnv)
    (fun k _ _ _ _ => k 0 0 0)

theorem marker_lower (ls : List L) (v : Term [] (Y ls)) (i : Branch) :
    let q := Base.hm (L := L) i
    let w := ev v emptyEnv
    marker ls w ≤ test ls w (ev q.root emptyEnv)
      (fun l => ev (q.alloc l) emptyEnv) (ev q.reader emptyEnv) := by
  intro q w
  have root : Below D (fun _ _ _ => (1 : Nat)) (ev q.root emptyEnv) := by
    intro _ x _ _ y _ _ z _
    cases i <;> exact Nat.succ_le_succ (Nat.zero_le _)
  have go (xs : List L) (x y : Val (arrows (tail xs))) (h : Below (arrows (tail xs)) x y) :
      let e := fun _ : L => ev Base.stateAlloc emptyEnv
      let r : Val R := fun k _ _ _ _ => k 0 0 0
      uncurry (tail xs) x (old xs e r) ≤ uncurry (tail xs) y (old xs e r) := by
    induction xs with
    | nil =>
      exact h _ _ (term_below q.reader emptyEnv emptyEnv (fun j => nomatch j))
    | cons l xs ih =>
      exact ih _ _ (h _ _ (term_below Base.stateAlloc emptyEnv emptyEnv (fun j => nomatch j)))
  exact go ls _ _ (term_below v emptyEnv emptyEnv (fun j => nomatch j) _ _ root)

/-- Two one-sided comparisons recover the exact HM row with the
same projected witness for all three choices of branch. -/
theorem exact_hm (ls : List L) (v : Term [] (X ls)) (i : Branch)
    (m : marker ls (ev (project ls) emptyEnv (ev v emptyEnv)) = 1)
    (h : depth ls (ev v emptyEnv) i charge = 1) :
    ((Base.hm i).row ls).Holds (.app (project ls) v) := by
  rw [holds]
  exact Nat.le_antisymm (Nat.le_trans (depth_upper ls v i) (Nat.le_of_eq h))
    (Nat.le_trans (Nat.le_of_eq m.symm) (marker_lower ls (.app (project ls) v) i))

end HOM.Unary
