import StirlingBoundSyntax

/-! Relate an arbitrary typed environment to the tokens read by a body.
The positions are fixed when translating. Values may vary on every call. -/
namespace Matching.StirlingBound
noncomputable section

variable {I : Type} {Γ : Ctx} {A a : Ty} {p : Experiment I A} {leaf : (I → Bool) → Bool}

inductive Fits (p : Experiment I A) (leaf : (I → Bool) → Bool) :
    (a : Ty) → Token I → Val Two a → Prop where
  | val (b : Bool) : Fits p leaf o (.val b) b
  | bit (b : Bool) : Fits p leaf B (.bit b) (chooseBit b)
  | low (s : SRow) : Fits p leaf Z (.low s) (zs.val Two s)
  | high (i : I) : Fits p leaf U (.high i) (us.val Two (p.tests.high i))
  | ask : Fits p leaf (Y A) .ask (eval model vacant (test p leaf))

structure Ready (p : Experiment I A) : Prop where
  legal : Allowed A A
  top : ∀ leaf i, Fits p leaf A (p.tests.top i) (p.table.val Two i)

theorem seven_ready : Ready orderSeven := ⟨.low,fun _ s => .low s⟩
theorem nine_ready : Ready orderNine := ⟨.high,fun _ u => .high u⟩

abbrev Index (Γ : Ctx) := ∀ {a}, Var Γ a → Nat

def Valid (p : Experiment I A) (leaf : (I → Bool) → Bool) (r : Index Γ)
    (e : Env I) (s : Assignment Two Γ) :=
  ∀ {a} (x : Var Γ a), Fits p leaf a (fetch e (.bound (r x))) (s x)

def indexCons (n : Nat) (r : Index Γ) : Index (a :: Γ)
  | _, .vz => n
  | _, .vs x => r x

def three (r : Index Γ) : Index (o :: o :: a :: Γ) :=
  indexCons 0 (indexCons 1 (indexCons 2 (fun x => r x + 7)))

def sevenIndex (r : Index Γ) : Index (FiveCtx Γ) :=
  indexCons 0 (indexCons 1 (indexCons 2 (indexCons 3 (indexCons 4
    (indexCons 5 (indexCons 6 (fun x => r x + 7)))))))

variable {e : Env I} {s : Assignment Two Γ} {r : Index Γ}

theorem old_fetch (t : Inputs I) (x y : Bool) (e : Env I) (n : Nat) :
    fetch (frame t x y ++ e) (.bound (n + 7)) = fetch e (.bound n) := by
  simp only [fetch,List.getD_eq_getElem?_getD,List.getElem?_append,frame_length]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel]

theorem valid_three (h : Valid p leaf r e s) {u : Token I} {v : Val Two a}
    (k : Fits p leaf a u v) (x y : Bool) :
    Valid p leaf (three (a := a) r) (frame (.one u) x y ++ e)
      (extend (D := Two) (a := o) y (extend (D := Two) (a := o) x (extend v s))) := by
  intro b i
  match i with
  | .vz => exact .val y
  | .vs .vz => exact .val x
  | .vs (.vs .vz) => exact k
  | .vs (.vs (.vs j)) =>
    change Fits p leaf _ (fetch (frame (.one u) x y ++ e) (.bound (r j + 7))) (s j)
    rw [old_fetch]; exact h j

def tupleEnv (s : Assignment Two Γ) (t : Tuple) (x y : Bool) : Assignment Two (FiveCtx Γ) :=
  extend (D := Two) (a := o) y (extend (D := Two) (a := o) x
    (extend (D := Two) (a := B) (chooseBit (t 4)) (extend (D := Two) (a := B) (chooseBit (t 3))
      (extend (D := Two) (a := B) (chooseBit (t 2)) (extend (D := Two) (a := B) (chooseBit (t 1))
        (extend (D := Two) (a := B) (chooseBit (t 0)) s))))))

theorem valid_seven (h : Valid p leaf r e s) (t : Tuple) (x y : Bool) :
    Valid p leaf (sevenIndex r) (frame (.bits t) x y ++ e) (tupleEnv s t x y) := by
  intro b i
  match i with
  | .vz => exact .val y
  | .vs .vz => exact .val x
  | .vs (.vs .vz) => exact .bit (t 4)
  | .vs (.vs (.vs .vz)) => exact .bit (t 3)
  | .vs (.vs (.vs (.vs .vz))) => exact .bit (t 2)
  | .vs (.vs (.vs (.vs (.vs .vz)))) => exact .bit (t 1)
  | .vs (.vs (.vs (.vs (.vs (.vs .vz))))) => exact .bit (t 0)
  | .vs (.vs (.vs (.vs (.vs (.vs (.vs j)))))) =>
    change Fits p leaf _ (fetch (frame (.bits t) x y ++ e) (.bound (r j + 7))) (s j)
    rw [old_fetch]; exact h j

def Agrees (p : Experiment I A) (r : Index Γ) (t : Tm Γ o) (a : Body I) :=
  ∀ leaf e s, Valid p leaf r e s → eval model s t = interpret p.tests leaf a e

def dummy : Body I := .tip (.given (.val false))

theorem agree_val (x : Var Γ o) :
    Agrees p r (.var x) (.tip (.bound (r x))) := by
  intro f env σ h
  have k := h x
  rw [eval,interpret]
  generalize fetch env (.bound (r x)) = v, σ x = w at k ⊢
  cases k; rfl

theorem agree_bit (x : Var Γ B) {a b : Tm Γ o} {l g : Body I}
    (left : Agrees p r a l) (right : Agrees p r b g) :
    Agrees p r (branch (.var x) a b) (.call (.bound (r x)) dummy l g) := by
  intro f env σ h
  have k := h x
  rw [branch,eval,eval,eval,interpret,left _ _ _ h,right _ _ _ h]
  generalize fetch env (.bound (r x)) = v, σ x = w at k ⊢
  cases k; rfl

def bindThree (t : Tm (o :: o :: a :: Γ) o) : Tm Γ (Probe a) := .lam (.lam (.lam t))

def bindSeven (t : Tm (FiveCtx Γ) o) : Tm Γ Q :=
  .lam (.lam (.lam (.lam (.lam (.lam (.lam t))))))

theorem agree_ask (ready : Ready p) (x : Var Γ (Y A)) {u : Tm (o :: o :: A :: Γ) o}
    {v : Body I} (arg : Agrees p (three r) u v) :
    Agrees p r (.app (.var x) (bindThree u)) (.call (.bound (r x)) v dummy dummy) := by
  intro f env σ h
  have k := h x
  rw [eval,eval,interpret]
  generalize fetch env (.bound (r x)) = tok, σ x = w at k ⊢
  cases k
  rw [model_test,node]
  apply congrArg (fun op => run p.tests.dom op f)
  funext i a b
  exact arg _ _ _ (valid_three h (ready.top f i) a b)

theorem agree_low (x : Var Γ Z) {u : Tm (FiveCtx Γ) o} {v l g : Body I}
    {a b : Tm Γ o} (arg : Agrees p (sevenIndex r) u v)
    (left : Agrees p r a l) (right : Agrees p r b g) :
    Agrees p r (branch (.app (.var x) (bindSeven u)) a b) (.call (.bound (r x)) v l g) := by
  intro f env σ h
  have k := h x
  rw [branch,eval,eval,eval,eval,interpret,left _ _ _ h,right _ _ _ h]
  generalize fetch env (.bound (r x)) = tok, σ x = w at k ⊢
  cases k with
  | low s =>
    rw [node]
    have op : probeTuple (D := Two) (eval model σ (bindSeven u)) =
        (fun t i j => interpret p.tests f v (frame (.bits t) i j ++ env)) := by
      funext t i j
      exact arg _ _ _ (valid_seven h t i j)
    exact congrArg (fun op' => run tuples op' (fun q =>
      chooseBit (s q) (interpret p.tests f l env) (interpret p.tests f g env))) op

theorem step_apply {J : Type} (d : Domain J) (lib : Library J a)
    (u : (J → Bool) → Bool) (g : Val Two (Probe a)) (x y : Bool) :
    (step d lib).val Two u g x y =
      run d (fun j => g (lib.val Two j)) (fun f => chooseBit (u f) x y) := rfl

theorem agree_high (x : Var Γ U) {u : Tm (o :: o :: Z :: Γ) o} {v l g : Body I}
    {a b : Tm Γ o} (arg : Agrees p (three r) u v)
    (left : Agrees p r a l) (right : Agrees p r b g) :
    Agrees p r (branch (.app (.var x) (bindThree u)) a b) (.call (.bound (r x)) v l g) := by
  intro f env σ h
  have k := h x
  rw [branch,eval,eval,eval,eval,interpret,left _ _ _ h,right _ _ _ h]
  generalize fetch env (.bound (r x)) = tok, σ x = w at k ⊢
  cases k with
  | high i =>
    rw [node]
    have op : (fun s => eval model σ (bindThree u) (zs.val Two s)) =
        (fun s x y => interpret p.tests f v (frame (.one (.low s)) x y ++ env)) := by
      funext s x y
      exact arg _ _ _ (valid_three h (.low s) x y)
    rw [us, step_apply, op]
    rfl

end
end Matching.StirlingBound
