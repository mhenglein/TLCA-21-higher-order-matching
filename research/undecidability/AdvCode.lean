import AdvRecipe

/-! # Typed registers and the syntax of an arithmetic body -/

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

/-! Curried finite products of inputs, and the term for the wrapper. -/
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

/-! The same arithmetic expressions instantiate at typed syntax and
at the counter model. Here is the evaluation lemma between them. -/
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

def bodyTm (s t : StateTm d Γ) (u : RepliesTm d Γ) (p : Recipe (Fin d)) : Tm Γ A :=
  .lam (use (syntaxOps (ren shift s) (ren shift t) (fun i => ren shift (u i))) (.var .vz) p)

theorem eval_body (e : Assignment Counts Γ) (s t : StateTm d Γ)
    (u : RepliesTm d Γ) (p : Recipe (Fin d)) :
    eval dark e (bodyTm s t u p) = fun x => use
      (arithmetic (eval dark e s) (eval dark e t) (fun i => eval dark e (u i))) x p := by
  funext x
  apply (eval_recipe (extend (a := C) x e) (ren shift s) (ren shift t)
    (fun i => ren shift (u i)) (.var .vz) p).trans
  simp only [weaken]
  rfl

/-! Registers use only the data atom and their order is at most four. -/
theorem pure_box (d : Nat) : Pure (Box d) := by
  induction d with
  | zero => exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | succ _ h => exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,h⟩

theorem box_order (d) : (Box d).order ≤ 4 := by
  induction d with
  | zero => decide
  | succ d h =>
    change max 4 (Box d).order ≤ 4
    omega

end Matching.Adversary.Arena.Code

/-! The three input restrictions use the same syntax traversal.
Binders checks just the annotations in a constant-free term. All
checks the type of every subterm, including redexes. -/
namespace Matching.Adversary.Fragment

variable {Γ Δ : Ctx} {a b : Ty} {P Q : Ty → Prop}

def Binders (P : Ty → Prop) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, _, .var _ => True
  | _, _, .con _ => False
  | _, _, .app f t => Binders P f ∧ Binders P t
  | _, _, @Tm.lam a _ _ t => P a ∧ Binders P t

def All (P : Ty → Prop) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, a, .var _ => P a
  | _, _, .con _ => False
  | _, b, .app f t => P b ∧ All P f ∧ All P t
  | _, _, @Tm.lam a _ b t => P (a ⇒ b) ∧ All P t

theorem result {t : Tm Γ a} (h : All P t) : P a := by
  cases t with
  | var => exact h
  | con => exact False.elim h
  | app | lam => exact h.1

theorem inspect {t : Tm Γ a} (h : Binders P t) (g : ∀ {b}, Var Γ b → Q b)
    (wide : ∀ {b}, P b → Q b) (app : ∀ {b c}, Q (b ⇒ c) → Q c)
    (lam : ∀ {b c}, P b → Q c → Q (b ⇒ c)) : All Q t := by
  induction t with
  | var i => exact g i
  | con => exact False.elim h
  | app f x ih k =>
    have l := ih h.1 g
    exact ⟨app (result l),l,k h.2 g⟩
  | lam _ ih =>
    have l := ih h.2 (by
      intro b i
      cases i with
      | vz => exact wide h.1
      | vs j => exact g j)
    exact ⟨lam h.1 (result l),l⟩

theorem no_symbol {t : Tm Γ a} (h : Binders P t) : symbols t = [] := by
  induction t with
  | var => rfl
  | con => exact False.elim h
  | app _ _ l r => rw [symbols,l h.1,r h.2]; rfl
  | lam _ l => exact l h.2

theorem rename {t : Tm Γ a} (h : Binders P t) (ρ : Ren Γ Δ) : Binders P (ren ρ t) := by
  induction t generalizing Δ with
  | var => trivial
  | con => exact False.elim h
  | app _ _ l r => exact ⟨l h.1 ρ,r h.2 ρ⟩
  | lam _ l => exact ⟨h.1,l h.2 (rlift ρ)⟩

theorem map {t : Tm Γ a} (h : All P t) (f : ∀ {b}, P b → Q b) (ρ : Ren Γ Δ) :
    All Q (ren ρ t) := by
  induction t generalizing Δ with
  | var => exact f h
  | con => exact False.elim h
  | app _ _ l r => exact ⟨f h.1,l h.2.1 ρ,r h.2.2 ρ⟩
  | lam _ l => exact ⟨f h.1,l h.2 (rlift ρ)⟩

theorem weaken {t : Tm Γ a} (h : All P t) (f : ∀ {b}, P b → Q b) : All Q t := by
  simpa only [ren_id] using (map h f (fun i => i))

theorem symbols_nil {t : Tm Γ a} (h : All P t) : symbols t = [] := by
  induction t with
  | var => rfl
  | con => exact False.elim h
  | app _ _ l r => rw [symbols,l h.2.1,r h.2.2]; rfl
  | lam _ l => exact l h.2

end Matching.Adversary.Fragment
