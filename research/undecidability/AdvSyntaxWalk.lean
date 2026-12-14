import AdvRecipe

/-! # Typed implementation of the controller -/

/-! Terms for the numerical tests. All indices in these small
combinators are local. No rigid symbol occurs in them. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

def cleanTm : Tm Γ (C ⇒ C) :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz))) (.lam (.var .vz)))
    (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz)))))

def watchTm (n : Nat) : Tm Γ (C ⇒ C ⇒ C) :=
  .lam (.lam (.lam (.lam
    (Powers.word (.app (.var (.vs (.vs (.vs .vz)))) (.lam (.var .vz)))
      (.app (.app (.var (.vs (.vs (.vs .vz))))
        (.lam (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))))
          (.var (.vs .vz))))) (.var .vz)) n))))

def passTm (v u : Tm Γ C) : Tm Γ C := .app (.app (watchTm 1) v) u
def testTm (v u : Tm Γ C) : Tm Γ C := .app (.app (watchTm 3) v) u

def marksTm : {d : Nat} → (Fin d → Tm Γ C) → Tm Γ C → Tm Γ C
  | 0, _, u => u
  | _+1, x, u => testTm (x 0) (marksTm (fun i => x i.succ) u)

theorem eval_n (e : Assignment Counts Γ) (n) : eval dark e (numeral n) = count n :=
  funext fun _ => funext (Powers.eval_numeral _ _ _ _)

theorem eval_clean (e : Assignment Counts Γ) (u : Tm Γ C) :
    eval dark e (.app cleanTm u) = clean (eval dark e u) := rfl

theorem eval_pass (e : Assignment Counts Γ) (p u : Tm Γ C) :
    eval dark e (passTm p u) = pass (eval dark e p) (eval dark e u) := rfl

theorem eval_test (e : Assignment Counts Γ) (p u : Tm Γ C) :
    eval dark e (testTm p u) = Probe.test (eval dark e p) (eval dark e u) := rfl

theorem eval_marks (e : Assignment Counts Γ) (x : Fin d → Tm Γ C) (u : Tm Γ C) :
    eval dark e (marksTm x u) = marks (fun i => eval dark e (x i)) (eval dark e u) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    exact congrArg (Probe.test (eval dark e (x 0))) (ih (fun i => x i.succ))

theorem weaken (e : Assignment Counts Γ) (x : Model a) (t : Tm Γ b) :
    eval dark (extend x e) (ren shift t) = eval dark e t := by
  rw [eval_ren]
  rfl

theorem eval_const (e : Assignment Counts Γ) (t : Tm [] a) :
    eval dark e (sub empty t) = eval dark nil t := by
  rw [eval_sub]
  congr 1
  funext _ i
  cases i

end Matching.Adversary.Arena.Code

/-! Curried finite products of inputs, and the term for the wrapper. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

abbrev Inputs (d : Nat) (Γ : Ctx) := Fin d → Tm Γ C
abbrev Body (d : Nat) (Γ : Ctx) :=
  ∀ {Δ : Ctx}, Ren Γ Δ → Inputs d Δ → Tm Δ C

def supply : {d : Nat} → Tm Γ (Box d) → Inputs d Γ → Tm Γ C
  | 0, h, _ => h
  | _+1, h, x => supply (.app h (x 0)) (fun i => x i.succ)

def pack : {d : Nat} → {Γ : Ctx} → Body d Γ → Tm Γ (Box d)
  | 0, _, f => f (fun j => j) Fin.elim0
  | k+1, _, f => .lam (pack (d := k)
      (fun ρ x => f (fun j => ρ (.vs j)) (Fin.cases (.var (ρ .vz)) x)))

def guardTm (t : Tm Γ (Box d)) : Tm Γ (Box d) :=
  pack (fun ρ x => marksTm x (.app cleanTm (supply (ren ρ t) x)))

theorem eval_supply (e : Assignment Counts Γ) (h : Tm Γ (Box d)) (x : Inputs d Γ) :
    eval dark e (supply h x) = offer (eval dark e h) (fun i => eval dark e (x i)) := by
  induction d with
  | zero => rfl
  | succ k ih => exact ih (.app h (x 0)) (fun i => x i.succ)

def Covers (e : Assignment Counts Γ) (ρ : Ren Γ Δ) (v : Assignment Counts Δ) :=
  ∀ {a} (i : Var Γ a), v (ρ i) = e i

theorem eval_along {e : Assignment Counts Γ} {ρ : Ren Γ Δ} {v : Assignment Counts Δ}
    (h : Covers e ρ v) (t : Tm Γ a) : eval dark v (ren ρ t) = eval dark e t := by
  rw [eval_ren]
  congr 1
  funext _ i
  exact h i

theorem eval_pack (e : Assignment Counts Γ) (f : Body d Γ) (v : VectorC d → Model C)
    (h : ∀ {Δ} (ρ : Ren Γ Δ) (x : Inputs d Δ) (u : Assignment Counts Δ), Covers e ρ u →
      eval dark u (f ρ x) = v (fun i => eval dark u (x i))) :
    eval dark e (pack f) = Probe.curry d v := by
  induction d generalizing Γ with
  | zero =>
    apply (h (fun i => i) Fin.elim0 e (fun _ => rfl)).trans
    exact congrArg v (funext fun i => i.elim0)
  | succ k ih =>
    funext y
    refine ih (extend (a := C) y e)
      (fun ρ x => f (fun j => ρ (.vs j)) (Fin.cases (.var (ρ .vz)) x))
      (fun z => v (Fin.cases y z)) ?_
    intro Δ ρ x u a
    apply (h (fun j => ρ (.vs j)) (Fin.cases (.var (ρ .vz)) x)
      u (fun i => a (.vs i))).trans
    apply congrArg v
    funext i
    cases i using Fin.cases with
    | zero => exact a .vz
    | succ => rfl

theorem eval_guard (e : Assignment Counts Γ) (t : Tm Γ (Box d)) :
    eval dark e (guardTm t) = guardBox (eval dark e t) := by
  unfold guardTm guardBox
  apply eval_pack
  intro Δ ρ x v h
  rw [eval_marks,eval_clean,eval_supply,eval_along h]

theorem guard_closed {v : Model (Box d)} (h : closed (Box d) v) :
    closed (Box d) (guardBox v) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨guardTm t,eval_guard _ _⟩

end Matching.Adversary.Arena.Code

/-! The same arithmetic expressions instantiate at typed syntax and
at the counter model. Here is the evaluation lemma between them. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

abbrev StateTm (d : Nat) (Γ : Ctx) := Tm Γ (Box d)
abbrev RepliesTm (d : Nat) (Γ : Ctx) := Fin d × Fin d → Tm Γ A

def tokenTm (m : Mode (Fin d)) (i : Fin d) : StateTm d Γ :=
  guardTm (pack (fun _ x =>
    fold Powers.join (numeral 1) (select m i (numeral 1) x) (List.finRange d)))

def sampleTm (s : StateTm d Γ) := supply s (fun _ => numeral 1)

def syntaxOps (s t : StateTm d Γ) (u : RepliesTm d Γ) : Algebra (Fin d) (Tm Γ C) :=
  ⟨numeral 1,numeral 2,Powers.join,supply s,supply t,fun i x => .app (u i) x⟩

def Denotes (e : Assignment Counts Γ) (t : Tm Γ C) (u : Model C) := eval dark e t = u

theorem denotes_mul (e : Assignment Counts Γ) {x y u v}
    (p : Denotes e x u) (q : Denotes e y v) :
    Denotes e (Powers.join x y) (mult u v) := by
  unfold Denotes at p q
  subst u
  subst v
  rfl

theorem eval_token (e : Assignment Counts Γ) (m : Mode (Fin d)) (i) :
    eval dark e (tokenTm m i) = token m i := by
  rw [tokenTm,eval_guard,token,tokenBody]
  apply congrArg guardBox
  apply eval_pack
  intro Δ ρ x v _
  apply fold_related (r := Denotes v) (eval_n v 1) (denotes_mul v)
  intro j
  unfold select
  split
  · rfl
  · exact eval_n _ _

theorem token_closed (m : Mode (Fin d)) (i) : closed (Box d) (token m i) :=
  ⟨tokenTm _ _,eval_token _ _ _⟩

theorem eval_sample (e : Assignment Counts Γ) (s : StateTm d Γ) :
    eval dark e (sampleTm s) = sample (eval dark e s) := by
  rw [sampleTm,eval_supply,sample]
  simp only [eval_n]

theorem eval_op (e : Assignment Counts Γ) (s : StateTm d Γ)
    {x y} (h : ∀ i, Denotes e (x i) (y i)) :
    Denotes e (supply s x) (offer (eval dark e s) y) := by
  unfold Denotes
  rw [eval_supply]
  exact congrArg _ (funext h)

theorem eval_recipe (e : Assignment Counts Γ) (s t : StateTm d Γ) (u : RepliesTm d Γ)
    (x : Tm Γ C) (p : Recipe (Fin d)) :
    eval dark e (use (syntaxOps s t u) x p) =
    use (arithmetic (eval dark e s) (eval dark e t) (fun i => eval dark e (u i)))
      (eval dark e x) p := by
  have a : Related (Denotes e) (syntaxOps s t u)
      (arithmetic (eval dark e s) (eval dark e t) (fun i => eval dark e (u i))) := by
    refine ⟨eval_n _ _,eval_n _ _,denotes_mul e,eval_op e s,eval_op e t,?_⟩
    intro i x y k
    exact congrArg (eval dark e (u i)) k
  exact a.use (x := x) rfl p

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

def bodyTm (s t : StateTm d Γ) (u : RepliesTm d Γ) (p : Recipe (Fin d)) : Tm Γ A :=
  .lam (use (syntaxOps (ren shift s) (ren shift t) (fun i => ren shift (u i))) (.var .vz) p)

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

theorem eval_body (e : Assignment Counts Γ) (s t : StateTm d Γ)
    (u : RepliesTm d Γ) (p : Recipe (Fin d)) :
    eval dark e (bodyTm s t u p) = fun x => use
      (arithmetic (eval dark e s) (eval dark e t) (fun i => eval dark e (u i))) x p := by
  funext x
  apply (eval_recipe (extend (a := C) x e) (ren shift s) (ren shift t)
    (fun i => ren shift (u i)) (.var .vz) p).trans
  simp only [weaken]
  rfl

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

end Matching.Adversary.Arena.Code

/-! Each operation calls its callback on a finite list of pairs.
It starts with the two ghost arguments and ends with all answers
available at once. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
abbrev ChildFn (d : Nat) := Model (Child (Box d))
abbrev Both (d : Nat) := Fin d × Fin d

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
    · rw [put,if_neg m]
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

end Matching.Adversary.Arena.Code

/-! Implement the finite list of calls under nested answer binders. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {w : Mode (Fin d)} {g : Fin d}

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
