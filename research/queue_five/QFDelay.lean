import QFEquation

/-! # Delay application arguments in the project normalizer

This is for testing actual substitutions, independently of the
row formulas. It does not occur in the reduction.
-/

namespace Matching.Adversary.Five

def Waiting : Ty → Type
  | .atom i => Tree i
  | .arr a b => Thunk (Waiting a) → Waiting b

structure Pause (a : Ty) where
  later : Obj a → Waiting a
  now : Waiting a → Obj a

def pause : (a : Ty) → Pause a
  | .atom _ => ⟨id,id⟩
  | .arr a b =>
    let A := pause a
    let B := pause b
    ⟨fun f v => B.later (f (A.now v.get)), fun g x => B.now (g (Thunk.mk fun _ => A.later x))⟩

theorem resume (a : Ty) :
    (∀ x, (pause a).now ((pause a).later x) = x) ∧
    (∀ y, (pause a).later ((pause a).now y) = y) := by
  induction a with
  | atom => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | arr a b left right =>
    constructor
    · intro f
      funext x
      change (pause b).now ((pause b).later (f ((pause a).now ((pause a).later x)))) = f x
      rw [left.1,right.1]
    · intro g
      funext v
      change (pause b).later ((pause b).now
        (g (Thunk.mk fun _ => (pause a).later ((pause a).now v.get)))) = g v
      rw [right.2]
      exact congrArg g (Thunk.ext (left.2 _))

abbrev Delayed (Γ : Ctx) := ∀ {a}, Var Γ a → Thunk (Waiting a)

variable {Γ : Ctx} {a b : Ty}

def waitBind (v : Thunk (Waiting a)) (e : Delayed Γ) : Delayed (a :: Γ)
  | _, .vz => v
  | _, .vs x => e x

def suspended {Γ : Ctx} {a : Ty} (e : Delayed Γ) : Tm Γ a → Waiting a
  | .var x => (e x).get
  | .con i => (pause _).later (rigid _ i)
  | .app f x => (suspended e f) (Thunk.mk fun _ => suspended e x)
  | .lam t => fun v => suspended (waitBind v e) t

theorem suspend_eval (t : Tm Γ a) (e : Delayed Γ) (d : Assignment Tree Γ)
    (ok : ∀ {b} (i : Var Γ b), (e i).get = (pause b).later (d i)) :
    suspended e t = (pause a).later (eval rigid d t) := by
  induction t with
  | var x => exact ok x
  | con => rfl
  | @app X A B f x hf hx =>
    rw [suspended,hf e d ok,eval]
    change (pause B).later (eval rigid d f ((pause A).now (suspended e x))) = _
    rw [hx e d ok,(resume A).1]
  | @lam A X B t ih =>
    funext v
    apply ih (waitBind v e) (extend ((pause A).now v.get) d)
    intro b i
    cases i with
    | vz => exact ((resume A).2 _).symm
    | vs i => exact ok i

def deferred (t : Tm Γ a) : Code :=
  let d : Delayed Γ := fun {b} x => Thunk.mk fun _ => (pause b).later (reflectVars x)
  (bridge a).down ((pause a).now (suspended d t)) Γ.length

theorem deferred_nf (t : Tm Γ a) : deferred t = nf t := by
  simp only [deferred,nf]
  rw [suspend_eval _ _ reflectVars (fun _ => rfl),(resume a).1]

def testConv (t u : Tm Γ a) := decide (deferred t = deferred u)

theorem testConv_iff (t u : Tm Γ a) : testConv t u = true ↔ Conv t u := by
  rw [testConv,deferred_nf,deferred_nf,decide_eq_true_eq,conv_iff]

/-- Factor tests avoid building a giant normal form of a failed product. -/
def testRows {m : Nat} (M : Queue.Machine m) (σ : Sub (Only M) []) :=
  (factors M).all fun t => testConv (sub σ t) (Powers.numeral 1)

theorem testRows_iff {m : Nat} (M : Queue.Machine m) (σ : Sub (Only M) []) :
    testRows M σ = true ↔ Solves (equation M) σ := by
  change _ ↔ Conv (sub σ (combine (factors M))) (Powers.numeral 2)
  rw [testRows,List.all_eq_true,combine_sub,combine_two,List.forall_mem_map]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  exact (testConv_iff _ _).trans (score_low (by decide : 1 < 3)).symm

end Matching.Adversary.Five
