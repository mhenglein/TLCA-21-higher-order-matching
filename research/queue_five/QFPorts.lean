import QFWorld

/-! # The fifth-order interface and uniform extraction -/

namespace Matching.Adversary.Five

inductive Port (M E : Type) where
  | put (a : M)
  | get (a : M)
  | stop (e : E)
  deriving DecidableEq

variable {M E : Type} {r s : Room}

def portTy : Port M E → Ty
  | .put _ => PutOp
  | .get _ => GetOp
  | .stop _ => StopOp

def unknown : List (Port M E) → Ty
  | [] => OneChild
  | a :: t => portTy a ⇒ unknown t

def putValue (o : Ops M E Nat) (a : M) : Value PutOp :=
  pack (a := Bi ⇒ TwoChild ⇒ Gnd) fun u x k =>
    o.move a u (fun _ => x) (fun p b => invoke k p (b false) (b true))

def getValue (o : Ops M E Nat) (a : M) : Value GetOp :=
  pack (a := Bi ⇒ Bi ⇒ OneChild ⇒ Gnd) fun u x y k =>
    o.move a u (fun j => proj j x y) (fun p b => invoke k p (b false))

def stopValue (o : Ops M E Nat) (e : E) : Value StopOp :=
  pack (a := Bi ⇒ Gnd) (o.stop e)

def assignment (o : Ops M E Nat) : (p : Port M E) → Value (portTy p)
  | .put a => putValue o a
  | .get a => getValue o a
  | .stop e => stopValue o e

def enterAll (o : Ops M E Nat) : (l : List (Port M E)) → Value (unknown l) → Value OneChild
  | [], x => x
  | a :: l, x => enterAll o l (x (assignment o a))

def answer (o : Ops M E Nat) (l : List (Port M E)) (x : Value (unknown l))
    (p : Frame Nat) (b : B Nat) : Nat := invoke (enterAll o l x) p b

theorem linked_put (r : Room) (a : M) :
    Linked PutOp (fun v : Scene M E r => putValue v.o a) := by
  apply linked_pack
  intro s _ p hp w i x hx u j k hk z l
  obtain ⟨m,e⟩ := open_frame (hp.backwards (i.thenMap (j.thenMap l)))
  obtain ⟨t,h⟩ := open_binary (linked_back (j.thenMap l) hx)
  obtain ⟨d,c⟩ := open_two (linked_back l hk)
  refine ⟨.move a m (fun _ => t) d,fun v => ?_⟩
  exact congr (congr (congrArg (v.o.move a) (e v))
    (congrArg (fun y _ => y) (h v))) (c v)

theorem linked_get (r : Room) (a : M) :
    Linked GetOp (fun v : Scene M E r => getValue v.o a) := by
  apply linked_pack
  intro s _ p hp w i x hx u j y hy z k g hg q l
  obtain ⟨m,e⟩ := open_frame (hp.backwards (i.thenMap (j.thenMap (k.thenMap l))))
  obtain ⟨t,h⟩ := open_binary (linked_back (j.thenMap (k.thenMap l)) hx)
  obtain ⟨t',h'⟩ := open_binary (linked_back (k.thenMap l) hy)
  obtain ⟨d,c⟩ := open_one (linked_back l hg)
  refine ⟨.move a m (fun b => proj b t t') d,fun v => ?_⟩
  refine congr (congr (congrArg (v.o.move a) (e v)) ?_) (c v)
  funext b
  cases b
  · exact h v
  · exact h' v

theorem linked_stop (r : Room) (e : E) :
    Linked StopOp (fun v : Scene M E r => stopValue v.o e) := by
  apply linked_pack
  intro s _ p hp w i x hx u j
  obtain ⟨m,g⟩ := open_frame (hp.backwards (i.thenMap j))
  obtain ⟨t,h⟩ := open_binary (linked_back j hx)
  exact ⟨.stop e m t, fun v => congr (congrArg (v.o.stop e) (g v)) (h v)⟩

theorem linked_port (r : Room) (a : Port M E) :
    Linked (portTy a) (fun v : Scene M E r => assignment v.o a) := by
  cases a with
  | put a => exact linked_put r a
  | get a => exact linked_get r a
  | stop e => exact linked_stop r e

theorem linked_all (l : List (Port M E)) (x : Family M E r (unknown l))
    (h : Linked (unknown l) x) :
    Linked OneChild (fun v => enterAll v.o l (x v)) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih _ (linked_app (a := portTy a) (b := unknown l) h (linked_port r a))

/-- One and the same body works for all operations, including all tests
and all reentries of a child. No purity or long form hypothesis on X. -/
theorem uniform_body (l : List (Port M E)) (X : Tm [] (unknown l)) :
    ∃ t : Body M E Unit Unit,
      ∀ (o : Ops M E Nat), o.bad = 3 → ∀ (p : Frame Nat) (b : B Nat),
        answer o l (eval failAt blank X) p b = run o (fun _ => p) (fun _ => b) void t := by
  have h := linked_all l _ (linked_closed M E root X)
  have k := linked_invoke h (stay root) ()
  obtain ⟨t,e⟩ := linked_body (linked_app k (linked_tag M E (r := root) ()))
  exact ⟨t,fun o ho p b => e ⟨o,ho,fun _ => p,fun _ => b,void⟩⟩

end Matching.Adversary.Five
