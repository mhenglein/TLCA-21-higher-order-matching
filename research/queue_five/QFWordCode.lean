import QFBasic

/-! # Evaluation of the word templates, including all reentries -/

namespace Matching.Adversary.Five

variable {Γ : Ctx} {a : Ty} {m : Nat}

local infixl:70 " @@ " => ap

def choiceN (b : Bool) (v : B Nat) (x : Nat) := if b then v x x else x

theorem val_chosen (b : Bool) (e : Assignment Nats Γ) (v : Piece Γ Bi) (x : Piece Γ Gnd) :
    valP e (chosenP b v x) = choiceN b (valP e v) (valP e x) := by cases b <;> rfl

theorem val_constant (e : Assignment Nats Γ) (x : Piece Γ Gnd) :
    valP e (constP x) = constU (valP e x) := by
  funext y
  exact val_wk e (b := Gnd) y x

theorem val_bad_tag (e : Assignment Nats Γ) (x : Piece Γ Gnd) :
    valP e (darkP x) = fun _ _ => valP e x := by
  funext l
  exact (val_wk e (b := Gnd) l (constP x)).trans (val_constant e x)

def baseEval : Assignment Nats Parameters :=
  bindVal (a := Gnd) (0 : Nat) (bindVal (a := Un) Nat.succ blank)

theorem root_word (z : Flags) (k : Value OneChild) :
    atCode (rootCode (.inr z)) k = binding z.ordered z.src
      (fun p g d s => invoke k (frame g d s) (mark p)) id id Nat.succ := by
  have h := congrFun (val_getSpawn z.ordered z.src
    (bindVal (a := OneChild) k baseEval)) k
  exact congrFun (congrFun (congrFun h id) id) Nat.succ

theorem stop_word (z : Flags) :
    atCode (stopCode (.inr z)) = pack (a := Bi ⇒ Gnd)
      (fun u v => u .a (choiceN z.src v (u .d (u .s 0)))) := by
  rcases z with ⟨o,(_|_),d,t⟩ <;> rfl

def stepPut (z : Flags) (k : Value TwoChild) :=
  binding z.ordered z.dst (fun p =>
    binding z.ordered z.data (fun q g d s => invoke k (frame g d s) (mark p) (mark q)))

def stepGet (z : Flags) (k : Value OneChild) :=
  binding z.ordered z.dst (fun p g d s => invoke k (frame g d s) (mark p))

def putN (z : Flags) : Value PutOp :=
  pack (a := Bi ⇒ TwoChild ⇒ Gnd) fun u v k =>
    let rest := stepPut z k (u .g) (u .d) (u .s)
    invoke k (set 3 .a (constU (u .a (choiceN z.src v rest))))
      (fun _ _ => (3 : Nat)) (fun _ _ => (3 : Nat))

def getN (z : Flags) : Value GetOp :=
  pack (a := Bi ⇒ Bi ⇒ OneChild ⇒ Gnd) fun u v w k =>
    let rest := stepGet z k (u .g) (u .d) (u .s)
    invoke k (set 3 .a (constU (u .a (choiceN z.src v (choiceN z.data w rest)))))
      (fun _ _ => (3 : Nat))

theorem const_at (e : Assignment Nats Γ) (bad x : Piece Γ Gnd) :
    (fun i => valP e (setP bad .a (constP x) i)) =
      set (valP e bad) .a (constU (valP e x)) := by
  funext i
  cases i <;> exact val_constant _ _

theorem val_putP (e : Assignment Nats Γ) (z : Flags) (bad : Piece Γ Gnd) (u : Bundle Γ)
    (v : Piece Γ Bi) (k : Piece Γ TwoChild) :
    valP e (putP (.inr z) bad u v k) =
      invoke (valP e k) (set (valP e bad) .a (constU (valP e (u .a)
        (choiceN z.src (valP e v) (stepPut z (valP e k)
          (valP e (u .g)) (valP e (u .d)) (valP e (u .s)))))))
        (fun _ _ => valP e bad) (fun _ _ => valP e bad) := by
  simp only [putP,val_ap,val_give,val_bad_tag,const_at,val_chosen,val_putSpawn]
  rfl

theorem val_getP (e : Assignment Nats Γ) (z : Flags) (bad : Piece Γ Gnd) (u : Bundle Γ)
    (v w : Piece Γ Bi) (k : Piece Γ OneChild) :
    valP e (getP (.inr z) bad u v w k) =
      invoke (valP e k) (set (valP e bad) .a (constU (valP e (u .a)
        (choiceN z.src (valP e v) (choiceN z.data (valP e w) (stepGet z (valP e k)
          (valP e (u .g)) (valP e (u .d)) (valP e (u .s))))))))
        (fun _ _ => valP e bad) := by
  simp only [getP,val_ap,val_give,val_bad_tag,const_at,val_chosen,val_getSpawn]
  rfl

theorem put_word (z : Flags) : atCode (putCode (.inr z)) = putN z := by
  funext a g d s v k
  let p : Frame Nat := tuple a g d s
  let e : Assignment Nats (TwoChild :: OneMore Parameters) :=
    bindVal k (bindVal v (added baseEval p))
  let f : Piece (TwoChild :: OneMore Parameters) Un := vr (.vs (acrossOne (.vs .vz)))
  let x : Piece (TwoChild :: OneMore Parameters) Gnd := vr (.vs (acrossOne .vz))
  exact val_putP e z (errorP f x) (fun i => vr (.vs (bundleOne Parameters i)))
    (vr (.vs .vz)) (vr .vz)

theorem get_word (z : Flags) : atCode (getCode (.inr z)) = getN z := by
  funext a g d s v w k
  let p : Frame Nat := tuple a g d s
  let e : Assignment Nats (OneChild :: TwoMore Parameters) :=
    bindVal k (bindVal w (bindVal v (added baseEval p)))
  let f : Piece (OneChild :: TwoMore Parameters) Un := vr (.vs (acrossTwo (.vs .vz)))
  let x : Piece (OneChild :: TwoMore Parameters) Gnd := vr (.vs (acrossTwo .vz))
  exact val_getP e z (errorP f x) (fun i => vr (.vs (bundleTwo Parameters i)))
    (vr (.vs (.vs .vz))) (vr (.vs .vz)) (vr .vz)

variable (M : Queue.Machine m)

def template (r : Row m) : (p : Token M) → Template (portTy p)
  | .put a => putCode (moveFlag M r a)
  | .get a => getCode (moveFlag M r a)
  | .stop e => stopCode (singleFlag r (.inl e.val))

def startCode (r : Row m) := rootCode (singleFlag r (.inl (start M)))

theorem template_value (r : Row m) (p : Token M) (h : Allows M p) :
    atCode (template M r p) = assignment (rowOps M r) p := by
  cases r with
  | inl z =>
    cases p with
    | stop e => exact basic_stop M z e
    | put a => exact basic_put M z a h
    | get a => exact basic_get M z a h
  | inr q =>
    cases p with
    | stop e =>
      erw [template,singleFlag,stop_word]
      rfl
    | put a =>
      rcases a with ⟨s,g,b⟩
      change g = false at h
      subst g
      erw [template,moveFlag,put_word]
      rfl
    | get a =>
      rcases a with ⟨s,g,b⟩
      change g = true at h
      subst g
      erw [template,moveFlag,get_word]
      rfl

theorem start_value (r : Row m) (k : Value OneChild) :
    atCode (startCode M r) k = rootValue M r (fun p b => invoke k p b) := by
  cases r with
  | inl z => exact basic_root z k
  | inr q => rw [startCode,singleFlag,root_word]; rfl

end Matching.Adversary.Five
