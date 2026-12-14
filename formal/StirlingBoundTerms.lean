import StirlingBoundCalls

/-!
Typed, beta-normal, eta-long tables, built directly in Matching.Tm.
The semantic equations hold over *every* base family. In particular they
apply to the project's normal-form model and the two-element lower bound.
-/
namespace Matching.StirlingBound
noncomputable section

abbrev o := Ty.atom 0
abbrev B := o ⇒ o ⇒ o
abbrev Q := B ⇒ B ⇒ B ⇒ B ⇒ B ⇒ B
abbrev Z := Q ⇒ B
abbrev G := Z ⇒ B
abbrev U := G ⇒ B
abbrev Probe (A : Ty) := A ⇒ B
abbrev Y (A : Ty) := Probe A ⇒ o
abbrev X (A : Ty) := Y A ⇒ o

variable {I : Type} {Γ : Ctx} {A : Ty} {D : Nat → Type}

def branch (q : Tm Γ B) (x y : Tm Γ o) : Tm Γ o := .app (.app q x) y

theorem long_tree (d : Domain I) (q : I → Tm Γ B) (hq : ∀ i, Head (q i))
    (leaf : (I → Bool) → Tm Γ o) (hl : ∀ f, Long (leaf f)) :
    Long (run d (fun i => branch (q i)) leaf) :=
  run_closed d _ _ Long (fun i _ _ a b => .base (.app (.app (hq i) a) b)) hl

theorem eval_tree (d : Domain I) (q : I → Tm Γ B) (leaf : (I → Bool) → Tm Γ o)
    (C : Constants D) (e : Assignment D Γ) :
    eval C e (run d (fun i => branch (q i)) leaf) =
      run d (fun i => eval C e (q i)) (fun f => eval C e (leaf f)) :=
  run_map d _ _ (eval C e) _ (fun _ _ _ => rfl)

def selectTm (b : Bool) : Tm (o :: o :: Γ) o :=
  chooseBit b (.var (.vs .vz)) (.var .vz)

theorem select_long (b : Bool) : Long (selectTm (Γ := Γ) b) := by
  cases b <;> exact .base (.var _)

theorem select_eval (C : Constants D) (e : Assignment D Γ) (x y : Val D o) (b : Bool) :
    eval C (extend y (extend x e)) (selectTm b) = chooseBit b x y := by
  cases b <;> rfl

def projection (b : Bool) : Tm Γ B := .lam (.lam (selectTm b))

theorem projection_long (b : Bool) : Long (projection (Γ := Γ) b) :=
  .lam (.lam (select_long b))

theorem projection_eval (C : Constants D) (e : Assignment D Γ) (b : Bool) :
    eval C e (projection b) = chooseBit b := by
  funext x y; exact select_eval _ _ _ _ _

/-- A library gives the same closed table in any ambient context.
    Its meaning is independent of both the rigids and the environment. -/
structure Library (I : Type) (A : Ty) where
  term : {Γ : Ctx} → I → Tm Γ A
  long : ∀ {Γ : Ctx} i, Long (term (Γ := Γ) i)
  val : (D : Nat → Type) → I → Val D A
  sound : ∀ {Γ : Ctx} {D : Nat → Type} (C : Constants D) (e : Assignment D Γ) i,
    eval C e (term i) = val D i

abbrev FiveCtx (Γ : Ctx) := o :: o :: B :: B :: B :: B :: B :: Γ

def bitVar (i : Fin 5) : Var (FiveCtx Γ) B :=
  match i with
  | 0 => .vs (.vs (.vs (.vs (.vs (.vs .vz)))))
  | 1 => .vs (.vs (.vs (.vs (.vs .vz))))
  | 2 => .vs (.vs (.vs (.vs .vz)))
  | 3 => .vs (.vs (.vs .vz))
  | 4 => .vs (.vs .vz)

def tupleOf {R : Type} (a b c d e : R) (i : Fin 5) : R :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

def qTerm (f : QRow) : Tm Γ Q :=
  .lam (.lam (.lam (.lam (.lam (.lam (.lam
    (run five (fun i => branch (.var (bitVar i))) (fun t => selectTm (f t)))))))))

def qVal (D : Nat → Type) (f : QRow) : Val D Q :=
  fun a b c d e x y => run five (tupleOf a b c d e) (fun t => chooseBit (f t) x y)

theorem q_sound (C : Constants D) (e : Assignment D Γ) (f : QRow) :
    eval C e (qTerm f) = qVal D f := by
  funext a b c d k x y
  let r : Assignment D (B :: B :: B :: B :: B :: Γ) := extend (a := B) k (extend (a := B) d (extend (a := B) c
    (extend (a := B) b (extend (a := B) a e))))
  have v (i : Fin 5) :
      eval C (extend (a := o) y (extend (a := o) x r)) (.var (bitVar i)) =
        tupleOf a b c d k i := by
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  change eval C (extend (a := o) y (extend (a := o) x r)) (run five
    (fun i => branch (.var (bitVar i))) (fun t => selectTm (f t))) = _
  rw [eval_tree]
  simp only [v,select_eval]
  rfl

def qs : Library QRow Q where
  term := qTerm
  long _ := .lam (.lam (.lam (.lam (.lam (.lam (.lam
    (long_tree five _ (fun _ => .var _) _ (fun _ => select_long _))))))))
  val := qVal
  sound := q_sound

def probeTuple (q : Val D Q) (t : Tuple) : Val D B :=
  q (chooseBit (t 0)) (chooseBit (t 1)) (chooseBit (t 2)) (chooseBit (t 3)) (chooseBit (t 4))

theorem q_lookup (D : Nat → Type) (f : QRow) (t : Tuple) :
    probeTuple (D := D) (qs.val D f) t = chooseBit (f t) := by
  funext x y
  have h : tupleOf (chooseBit (R := D 0) (t 0)) (chooseBit (t 1)) (chooseBit (t 2))
      (chooseBit (t 3)) (chooseBit (t 4)) = fun i => chooseBit (t i) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  unfold probeTuple qs qVal
  dsimp only
  erw [h]
  exact lookup five t (fun s => chooseBit (f s) x y)

def readTuple (t : Tuple) : Tm (o :: o :: Q :: Γ) B :=
  .app (.app (.app (.app (.app (.var (.vs (.vs .vz))) (projection (t 0)))
    (projection (t 1))) (projection (t 2))) (projection (t 3))) (projection (t 4))

theorem tuple_head (t : Tuple) : Head (readTuple (Γ := Γ) t) :=
  .app (.app (.app (.app (.app (.var _) (projection_long _)) (projection_long _))
    (projection_long _)) (projection_long _)) (projection_long _)

theorem tuple_eval (C : Constants D) (e : Assignment D Γ) (q : Val D Q)
    (x y : Val D o) (t : Tuple) :
    eval C (extend y (extend x (extend q e))) (readTuple t) = probeTuple (D := D) q t := by
  simp only [readTuple,eval,projection_eval,extend,probeTuple]

def zLib (d : Domain Tuple) : Library SRow Z where
  term s := .lam (.lam (.lam
    (run d (fun t => branch (readTuple t)) (fun f => selectTm (s f)))))
  long _ := .lam (.lam (.lam (long_tree _ _ tuple_head _ (fun _ => select_long _))))
  val D s := fun q x y => run d (probeTuple (D := D) q) (fun f => chooseBit (s f) x y)
  sound C e s := by
    funext q x y
    simp only [eval,eval_tree,tuple_eval,select_eval]

theorem zLib_lookup (d : Domain Tuple) (D : Nat → Type) (s : SRow) (f : QRow) :
    (zLib d).val D s (qs.val D f) = chooseBit (s f) := by
  funext x y
  have h := funext (q_lookup D f)
  change run d (probeTuple (D := D) (qs.val D f)) (fun g => chooseBit (s g) x y) = _
  rw [h]
  exact lookup d f (fun g => chooseBit (s g) x y)

def zs := zLib tuples

theorem z_lookup (D : Nat → Type) (s : SRow) (f : QRow) :
    zs.val D s (qs.val D f) = chooseBit (s f) := zLib_lookup tuples D s f

/-- One more pair of arrows makes all truth tables over the previous tests. -/
def step (d : Domain I) (lib : Library I A) :
    Library ((I → Bool) → Bool) (Probe (Probe A)) where
  term h := .lam (.lam (.lam (run d
    (fun i => branch (.app (.var (.vs (.vs .vz))) (lib.term i)))
    (fun f => selectTm (h f)))))
  long _ := .lam (.lam (.lam (long_tree _ _
    (fun i => .app (.var _) (lib.long i)) _ (fun _ => select_long _))))
  val D h := fun q x y => run d (fun i => q (lib.val D i)) (fun f => chooseBit (h f) x y)
  sound C e h := by
    funext q x y
    simp only [eval,eval_tree,extend,lib.sound,select_eval]

theorem step_lookup (d : Domain I) (lib : Library I A) (D : Nat → Type)
    (h : (I → Bool) → Bool) (q : Val D (Probe A)) (f : I → Bool)
    (ok : ∀ i, q (lib.val D i) = chooseBit (f i)) :
    (step d lib).val D h q = chooseBit (h f) := by
  funext x y
  change run d (fun i => q (lib.val D i)) (fun g => chooseBit (h g) x y) = _
  rw [funext ok]
  exact lookup d f (fun g => chooseBit (h g) x y)

def gs := step qRows qs
def us := step sRows zs
def vs := step hRows gs

theorem g_lookup (D : Nat → Type) (h : HRow) (s : SRow) :
    gs.val D h (zs.val D s) = chooseBit (h s) :=
  step_lookup _ _ _ _ _ _ (z_lookup D s)

theorem u_lookup (D : Nat → Type) (u : URow) (h : HRow) :
    us.val D u (gs.val D h) = chooseBit (u h) :=
  step_lookup _ _ _ _ _ _ (g_lookup D h)

theorem v_lookup (D : Nat → Type) (v : URow → Bool) (u : URow) :
    vs.val D v (us.val D u) = chooseBit (v u) :=
  step_lookup _ _ _ _ _ _ (u_lookup D u)

end
end Matching.StirlingBound
