import AdvCode
import AdvProbeView

/-! # Returning an answer through a continuation -/

namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {a : Act}
  {s t : State d} {u : Replies d} {v : Port (Fin d)} {w : Children (Fin d)}

theorem token_view (B : Board (Fin d)) (i : Name n) :
    View (Gate B) (fun r => tokenBody r.mode (r.slots i)) :=
  Or.inr (Or.inr ⟨_,mask_circuit B i,fun _ => body_reads _ _⟩)

def watch (y : Model C) (f : Model A) : Model A := fun x => pass y (f x)

def stopRaw (B : Board (Fin d)) (m : Mode (Fin d)) (s : State d) : Model A :=
  watch (sample s) (fun x => use (arithmetic s s (fun _ => id)) x (finish B m))

def stepRaw (B : Board (Fin d)) (P : Palette (Fin d)) (a : Act)
    (m : Mode (Fin d)) (s t : State d) (u : Replies d) : Model A :=
  watch (sample s) (watch (sample t) (watch (u (B.ghost,B.ghost) (count 1))
    (fun x => use (arithmetic s t u) x (visit B P a m))))

def answer (f : Model A) : Model A := guardBox (d := 1) f

def done (B : Board (Fin d)) (m : Mode (Fin d)) (_g : Fin d) (s : State d) :=
  answer (stopRaw B m s)

def join (B : Board (Fin d)) (P : Palette (Fin d)) (m : Mode (Fin d)) (_g : Fin d)
    (a : Act) (s t : State d) (u : Replies d) := answer (stepRaw B P a m s t u)

theorem watch_ok {y} (h : ∃ i : Pos, y = count i.val) (f) : watch y f = f := by
  obtain ⟨i,rfl⟩ := h
  exact funext fun _ => pass_pos _ _

theorem answer_acts {f g} (h : Acts f g) : Acts f (answer g) := by
  intro i
  obtain ⟨j,k,l⟩ := h i
  have t : answer g (count i.val) = clean (g (count i.val)) :=
    offer_guard (d := 1) g (fun _ => i)
  rw [t,k,clean_count]
  exact ⟨j,rfl,l⟩

theorem stop_acts (p : Reads v s) (B : Board (Fin d)) (m : Mode (Fin d)) :
    Acts (stopAt B m v) (stopRaw B m s) := by
  unfold stopRaw
  erw [watch_ok (sample_ok p)]
  intro i
  have h := means_use p p (w := fun _ => id) (y := fun _ => id)
    (fun _ x => Means.id x) i (finish B m)
  rw [finish_eq] at h
  exact h

theorem step_acts {z} (p : Reads v s) (q : Reads z t) (h : ∀ i, Acts (w i) (u i))
    (B : Board (Fin d)) (P : Palette (Fin d)) (a) (m) :
    Acts (stepAt B P a m v z w) (stepRaw B P a m s t u) := by
  unfold stepRaw
  erw [watch_ok (sample_ok p),watch_ok (sample_ok q),watch_ok (child_ok h _)]
  intro i
  have k := means_use p q h i (visit B P a m)
  rw [visit_eq] at k
  exact k

end Matching.Adversary.Arena.Code

/-! Uniform failure and zero cases do not depend on which child
is later inspected. In the positive case use the gate proof. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

variable {B : Board (Fin d)} {P : Palette (Fin d)} {a : Act}
  {s t : Terms d n} {u : Results d (n+2)} {v : Results d n}

def Response (B : Board (Fin d)) (v : Results d n) := View (d := 1) (Gate B) v

theorem response_of_gate {f : Wires (Fin d) n} (p : Gate B f)
    (h : ∀ r, Acts (f r) (v r)) : Response B v :=
  Or.inr (Or.inr ⟨_,Circuit.apply p (.input (0 : Fin 1)),fun r x => h r (x 0)⟩)

theorem extract_gate {f : Formula (Row (Fin d) n) (Fin 1)}
    (p : Circuit (Gate B) f) (h : Positive (d := 1) v f) :
    ∃ w, Gate B w ∧ ∀ r, Acts (w r) (v r) :=
  ⟨_,diag_gate p,fun r i => h r (fun _ => i)⟩

theorem watch_fail {x : Row (Fin d) n → Model C} (h : ∀ r y, x r id y = none) :
    Response B (fun r => watch (x r) (v r)) := by
  left
  intro r i y
  exact h _ _

theorem watch_zero {x : Row (Fin d) n → Model C} (h : ∀ r, x r = count 0) :
    Response B (fun r => watch (x r) (v r)) := by
  right; left
  intro r i
  dsimp only [ValueAt]
  rw [h]
  rfl

theorem watch_success {x : Row (Fin d) n → Model C}
    (h : ∀ r, ∃ i : Pos, x r = count i.val) (p : Response B v) :
    Response B (fun r => watch (x r) (v r)) := by
  have k : (fun r => watch (x r) (v r)) = v := funext fun _ => watch_ok (h _) _
  rw [k]
  exact p

theorem watch_state (p : View (Gate B) s)
    (k : ∀ f, Circuit (Gate B) f → (∀ r, Reads (f r) (s r)) → Response B v) :
    Response B (fun r => watch (sample (s r)) (v r)) := by
  rcases p with h|h|⟨f,q,h⟩
  · exact watch_fail (fun r => h r (fun _ => number one))
  · exact watch_zero (fun r => h r (fun _ => number one))
  · exact watch_success (fun r => sample_ok (h r)) (k f q h)

theorem watch_child (p : Response B u)
    (k : ∀ f, Gate B f → (∀ r, Acts (f r) (u r)) → Response B v) :
    Response B (fun r => watch (u (more r (B.ghost,B.ghost)) (count 1)) (v r)) := by
  rcases p with h|h|⟨f,q,h⟩
  · exact watch_fail (fun r => h (more r (B.ghost,B.ghost)) (fun _ => number one))
  · exact watch_zero (fun r => h (more r (B.ghost,B.ghost)) (fun _ => number one))
  · obtain ⟨w,l,e⟩ := extract_gate q h
    refine watch_success ?_ (k w l e)
    intro r
    obtain ⟨i,z,_⟩ := e (more r (B.ghost,B.ghost)) (number one)
    exact ⟨i,z⟩

theorem stop_view (T : Triple (Fin d)) (p : View (Gate B) s) :
    Response B (fun r => stopRaw B r.mode (s r)) := by
  unfold stopRaw
  apply watch_state p
  intro f k h
  apply response_of_gate (stop_gate T k)
  intro r
  have l := stop_acts (h r) B r.mode
  unfold stopRaw at l
  erw [watch_ok (sample_ok (h r))] at l
  exact l

theorem step_view (P : Palette (Fin d)) (a) (p : View (Gate B) s)
    (q : View (Gate B) t) (k : Response B u) :
    Response B (fun r => stepRaw B P a r.mode (s r) (t r) (fun i => u (more r i))) := by
  unfold stepRaw
  apply watch_state p
  intro f b h
  apply watch_state q
  intro g c l
  apply watch_child k
  intro w z j
  apply response_of_gate (step_gate P a b c z)
  intro r
  have m := step_acts (h r) (l r) (w := children w r) (u := fun i => u (more r i))
    (fun i => j (more r i)) B P a r.mode
  unfold stepRaw at m
  have e := child_ok (w := children w r) (u := fun i => u (more r i))
    (fun i => j (more r i)) (B.ghost,B.ghost)
  erw [watch_ok (sample_ok (h r)),watch_ok (sample_ok (l r)),watch_ok e] at m
  exact m

end Matching.Adversary.Arena.Code

/-! Encode both ways to return a protected answer. The child inputs
will be bound by a finite nest of calls. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

def keepTm (t : Tm Γ C) (v : Tm Γ A) : Tm Γ A :=
  .lam (passTm (ren shift t) (.app (ren shift v) (.var .vz)))

def doneTm (B : Board (Fin d)) (w : Mode (Fin d)) (s : StateTm d Γ) : Tm Γ A :=
  guardTm (d := 1) (keepTm (sampleTm s)
    (bodyTm s s (fun _ => .lam (.var .vz)) (finish B w)))

def joinTm (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act)
    (s t : StateTm d Γ) (u : RepliesTm d Γ) : Tm Γ A :=
  guardTm (d := 1) (keepTm (sampleTm s) (keepTm (sampleTm t)
    (keepTm (.app (u (B.ghost,B.ghost)) (numeral 1)) (bodyTm s t u (visit B P a w)))))

theorem eval_keep (e : Assignment Counts Γ) (t : Tm Γ C) (v : Tm Γ A) :
    eval dark e (keepTm t v) = watch (eval dark e t) (eval dark e v) := by
  funext x
  change eval dark (extend (a := C) x e)
    (passTm (ren shift t) (.app (ren shift v) (.var .vz))) = _
  rw [eval_pass,weaken]
  exact congrArg (pass (eval dark e t)) (congrFun (weaken e (a := C) x v) x)

theorem eval_done (e : Assignment Counts Γ) (B : Board (Fin d))
    (w : Mode (Fin d)) (g : Fin d) (s : StateTm d Γ) :
    eval dark e (doneTm B w s) = done B w g (eval dark e s) := by
  erw [doneTm,eval_guard (d := 1),eval_keep,eval_sample,eval_body]
  rfl

theorem eval_join (e : Assignment Counts Γ) (B : Board (Fin d)) (P : Palette (Fin d))
    (w : Mode (Fin d)) (g : Fin d) (a : Act) (s t : StateTm d Γ) (u : RepliesTm d Γ) :
    eval dark e (joinTm B P w a s t u) =
    join B P w g a (eval dark e s) (eval dark e t) (fun i => eval dark e (u i)) := by
  erw [joinTm,eval_guard (d := 1),eval_keep,eval_sample,eval_keep,eval_sample,eval_keep,eval_body]
  have h : eval dark e (.app (u (B.ghost,B.ghost)) (numeral 1)) =
      eval dark e (u (B.ghost,B.ghost)) (count 1) :=
    congrArg (eval dark e (u (B.ghost,B.ghost))) (eval_n e 1)
  rw [h]
  rfl

theorem done_closed (B : Board (Fin d)) (w : Mode (Fin d)) (g) {s : State d}
    (p : closed (Box d) s) : closed A (done B w g s) := by
  obtain ⟨t,rfl⟩ := p
  exact ⟨doneTm _ _ t,eval_done _ _ _ g _⟩

theorem join_closed (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (g) (a)
    {s t : State d} {u : Replies d} (p : closed (Box d) s) (q : closed (Box d) t)
    (h : ∀ i, closed A (u i)) : closed A (join B P w g a s t u) := by
  obtain ⟨x,rfl⟩ := p
  obtain ⟨y,rfl⟩ := q
  let v := fun i => Classical.choose (h i)
  have k : (fun i => eval dark nil (v i)) = u := funext fun i => Classical.choose_spec (h i)
  refine ⟨joinTm B P w a x y v,?_⟩
  rw [eval_join _ _ _ _ g,k]

/-! Each operation calls its callback on a finite list of pairs.
It starts with the two ghost arguments and ends with all answers
available at once. -/
abbrev ChildFn (d : Nat) := Model (Child (Box d))

variable {B : Board (Fin d)} {P : Palette (Fin d)} {w : Mode (Fin d)} {g : Fin d}

def put (u : Both d → X) (i : Both d) (x : X) : Both d → X :=
  fun j => if j = i then x else u j

def walk (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (g : Fin d)
    (a : Act) (s t : State d) (h : ChildFn d) (k : Model Obs) :
    List (Both d) → Replies d → Model Ans
  | [], u => k (join B P w g a s t u)
  | i :: l, u => h (token w i.1) (token w i.2)
      (fun x => walk B P w g a s t h k l (put u i x))

def action (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (g : Fin d)
    (a : Act) : Model (Step (Box d)) :=
  fun s t h k => walk B P w g a s t h k ((g,g) :: P.pairs) (fun _ => id)

theorem completes (a : Act) (s t : State d) (h : ChildFn d) (k : Model Obs) (v : Replies d)
    (p : ∀ i (c : Model Obs), h (token w i.1) (token w i.2) c = c (v i))
    (l : List (Both d)) (u : Replies d) (e : ∀ i, i ∉ l → u i = v i) :
    walk B P w g a s t h k l u = k (join B P w g a s t v) := by
  induction l generalizing u with
  | nil =>
    have q : u = v := funext fun i => e i (by simp)
    rw [q]
    rfl
  | cons i l ih =>
    apply (p i (fun x => walk B P w g a s t h k l (put u i x))).trans
    apply ih
    intro j b
    by_cases m : j = i
    · simp [put,m]
    · rw [put,ite_eq_right m]
      exact e j (by simp [m,b])

def engine (B : Board (Fin d)) (P : Palette (Fin d)) : Engine (Fin d) (Box d) where
  token := token
  done := done B
  join := join B P
  action := action B P
  returns := by
    intro w g a s t h k v p
    apply completes a s t h k v p ((g,g) :: P.pairs) (fun _ => id)
    exact fun i b => (b (List.mem_cons_of_mem _ (P.covers i))).elim
  escapes := by
    intro w g a s t h k y p
    exact p _

/-! Implement the finite list of calls under nested answer binders. -/

def save (u : RepliesTm d Γ) (i : Both d) : RepliesTm d (A :: Γ) :=
  put (fun j => ren shift (u j)) i (.var .vz)

def walkTm (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act) :
    {Γ : Ctx} → StateTm d Γ → StateTm d Γ → Tm Γ (Child (Box d)) → Tm Γ Obs →
      List (Both d) → RepliesTm d Γ → Tm Γ Ans
  | _, s,t,_,k,[],u => .app k (joinTm B P w a s t u)
  | _, s,t,h,k,i :: l,u => .app (.app (.app h (tokenTm w i.1)) (tokenTm w i.2))
      (.lam (walkTm B P w a (ren shift s) (ren shift t) (ren shift h) (ren shift k) l (save u i)))

def actionTm (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (g : Fin d)
    (a : Act) : Tm Γ (Step (Box d)) :=
  .lam (.lam (.lam (.lam (walkTm B P w a (.var (.vs (.vs (.vs .vz))))
    (.var (.vs (.vs .vz))) (.var (.vs .vz)) (.var .vz) ((g,g) :: P.pairs)
    (fun _ => .lam (.var .vz))))))

def haltTm (B : Board (Fin d)) (w : Mode (Fin d)) : Tm Γ (Halt (Box d)) :=
  .lam (.lam (.app (.var .vz) (doneTm B w (.var (.vs .vz)))))

theorem eval_save (e : Assignment Counts Γ) (u : RepliesTm d Γ) (x : Model A) (i : Both d) :
    (fun j => eval dark (extend x e) (save u i j)) =
      put (fun j => eval dark e (u j)) i x := by
  funext j
  unfold save put
  split
  · rfl
  · exact weaken _ _ _

theorem eval_walk (e : Assignment Counts Γ) (B : Board (Fin d)) (P : Palette (Fin d))
    (w : Mode (Fin d)) (g : Fin d) (a : Act) (s t : StateTm d Γ) (h : Tm Γ (Child (Box d)))
    (k : Tm Γ Obs) (l : List (Both d)) (u : RepliesTm d Γ) :
    eval dark e (walkTm B P w a s t h k l u) =
    walk B P w g a (eval dark e s) (eval dark e t) (eval dark e h) (eval dark e k) l
      (fun i => eval dark e (u i)) := by
  induction l generalizing Γ with
  | nil => exact congrArg (eval dark e k) (eval_join e B P w g a s t u)
  | cons i l ih =>
    have q : eval dark e (.app (.app h (tokenTm w i.1)) (tokenTm w i.2)) =
        eval dark e h (token w i.1) (token w i.2) :=
      congr (congrArg (eval dark e h) (eval_token e w i.1)) (eval_token e w i.2)
    rw [walkTm,eval]
    erw [q]
    apply congrArg (eval dark e h (token w i.1) (token w i.2))
    funext x
    apply (ih (extend x e) (ren shift s) (ren shift t) (ren shift h) (ren shift k) (save u i)).trans
    rw [weaken,weaken,weaken,weaken,eval_save]

theorem eval_action (e : Assignment Counts Γ) (B : Board (Fin d)) (P : Palette (Fin d))
    (w : Mode (Fin d)) (g : Fin d) (a) :
    eval dark e (actionTm B P w g a) = action B P w g a := by
  funext s t h k
  exact eval_walk (extend (a := Obs) k (extend (a := Child (Box d)) h
    (extend (a := Box d) t (extend (a := Box d) s e)))) B P w g a
    (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))) (.var (.vs .vz)) (.var .vz)
    ((g,g) :: P.pairs) (fun _ => .lam (.var .vz))

theorem eval_halt (e : Assignment Counts Γ) (B : Board (Fin d)) (w : Mode (Fin d))
    (g : Fin d) : eval dark e (haltTm B w) =
      fun (s : State d) (k : Model Obs) => k (done B w g s) := by
  funext s k
  exact congrArg k (eval_done (extend (a := Obs) k (extend (a := Box d) s e))
    B w g (.var (.vs .vz)))

end Matching.Adversary.Arena.Code
