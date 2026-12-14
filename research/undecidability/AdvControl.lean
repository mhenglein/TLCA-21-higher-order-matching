import AdvProtocol

/-! A first semantic layer for the arena interface.  This file is deliberately
    independent of the queue reduction.  The relation below records data
    expressions at atom `0` and one observer exit at atom `1`. -/
namespace Matching.Adversary.Arena

open Trim
open Powers (Model dark Counts nil black)

variable {D : Type} {T : Ty} {L : Language D} {e : Engine D T}

abbrev Kappa := Nat → Model Obs

abbrev Family (D : Type) (n : Nat) (Γ : Ctx) (a : Ty) :=
  Row D n → Assignment Counts Γ → Kappa → Model a

abbrev EnvFamily (D : Type) (n : Nat) (Γ : Ctx) :=
  ∀ {a}, Var Γ a → Family D n Γ a

def rebase {n m : Nat} {Γ Δ : Ctx} {a : Ty}
    (f : Family D n Γ a) (ρ : Index n m) (σ : Ren Γ Δ) (τ : Nat → Nat) :
    Family D m Δ a :=
  fun w z k => f (pull ρ w) (fun i => z (σ i)) (fun j => k (τ j))

def DataFamily {n : Nat} (Γ : Ctx) (a : Ty)
    (v : Row D n → Assignment Counts Γ → Model a) : Prop :=
  Data (n := n) (Γ := Γ) (L := L) a v

def Good {n : Nat} {Γ : Ctx} (a : Ty) (f : Family D n Γ a) : Prop :=
  match a with
  | .atom 0 =>
      ∃ v : Row D n → Assignment Counts Γ → Model (O 0),
        DataFamily (L := L) Γ (O 0) v ∧
          ∀ w z k, f w z k = v w z
  | .atom 1 =>
      match Γ with
      | [] =>
          (∀ w z k, f w z k = none) ∨
            ∃ (j : Nat) (v : Row D n → Model A),
              DataFamily (L := L) [] A (fun w _ => v w) ∧
              ∀ w z k, f w z k = k j (v w)
      | _ :: _ => True
  | .atom i => ∀ w z k, f w z k = black (.atom i)
  | a ⇒ b =>
      ∀ {m Δ} (ρ : Index n m) (σ : Ren Γ Δ) (τ : Nat → Nat)
        (v : Family D m Δ a),
        Good a v → Good b (fun w z k => (rebase f ρ σ τ) w z k (v w z k))

theorem data_rebase {n m : Nat} {Γ Δ : Ctx} {a : Ty}
    {v : Row D n → Assignment Counts Γ → Model a}
    (h : Data (L := L) a v) (ρ : Index n m) (σ : Ren Γ Δ) :
    Data (L := L) a (fun w z => v (pull ρ w) (fun i => z (σ i))) := by
  induction h generalizing m Δ with
  | var i => exact Data.var (σ i)
  | con a => exact Data.con a
  | atom h => exact Data.atom (L.reindex h ρ)
  | app hf hx ihf ihx =>
      exact Data.app (ihf ρ σ) (ihx ρ σ)
  | @lam Γ a b v h ih =>
      have hb := ih ρ (rlift (b := a) σ)
      have hl := Data.lam hb
      change Data L (a ⇒ b)
        (fun w z x => v (pull ρ w)
          (fun i => (extend x (fun j => z (σ j))) i))
      have eqv :
          (fun w z x => v (pull ρ w)
            (fun i => (extend x (fun j => z (σ j))) i)) =
          (fun w z x => v (pull ρ w)
            (fun i => (extend x z) (rlift σ i))) := by
        funext w z x
        have heq :
            (fun {q} (i : Var (a :: Γ) q) =>
              (extend x (fun {r} (j : Var Γ r) => z (σ j))) i) =
            (fun {q} (i : Var (a :: Γ) q) =>
              (extend x z) (rlift (b := a) σ i)) := by
          funext _ i
          cases i <;> rfl
        exact congrArg (fun q : Assignment Counts (a :: Γ) => v (pull ρ w) q) heq
      rw [eqv]
      exact hl

def compIndex {n m l : Nat} (ρ : Index n m) (τ : Index m l) : Index n l :=
  fun i => point τ (ρ i)

theorem pull_comp {n m l : Nat} (ρ : Index n m) (τ : Index m l)
    (w : Row D l) : pull ρ (pull τ w) = pull (compIndex ρ τ) w := by
  cases w with
  | mk mode slots =>
      change Row.mk mode (fun i => slots (point τ (point ρ i))) =
        Row.mk mode (fun i => slots (point (compIndex ρ τ) i))
      have hs : (fun i => slots (point τ (point ρ i))) =
          (fun i => slots (point (compIndex ρ τ) i)) := by
        funext i
        cases i with
        | none => rfl
        | some i =>
            cases ρ i with
            | none => rfl
            | some j => rfl
      rw [hs]

theorem good_rebase {n m : Nat} {Γ Δ : Ctx} {a : Ty}
    {f : Family D n Γ a} (h : Good (L := L) a f) (ρ : Index n m)
    (σ : Ren Γ Δ) (τ : Nat → Nat) :
    Good (L := L) a (rebase f ρ σ τ) := by
  induction a generalizing n m Γ Δ with
  | atom i =>
      cases i with
      | zero =>
          rcases h with ⟨v,hv,he⟩
          refine ⟨fun w z => v (pull ρ w) (fun i => z (σ i)), ?_, ?_⟩
          exact data_rebase hv ρ σ
          intro w z k
          rw [rebase, he]
      | succ i =>
          cases i with
          | zero =>
              cases Γ with
              | nil =>
                  cases Δ with
                  | nil =>
                      rcases h with h | ⟨j,v,hv,he⟩
                      · left
                        intro w z k
                        rw [rebase]
                        have hz : (fun {a} (i : Var [] a) => z (σ i)) =
                            (fun {a} (i : Var [] a) => nomatch i) := by
                          funext _ i
                          exact nomatch i
                        rw [hz]
                        exact h (pull ρ w) (fun {a} i => nomatch i)
                          (fun q => k (τ q))
                      · refine Or.inr ⟨τ j, fun w => v (pull ρ w), ?_, ?_⟩
                        exact data_rebase hv ρ (fun x => x)
                        intro w z k
                        rw [rebase, he]
                  | cons d ds => simp [Good]
              | cons d ds =>
                  cases Δ with
                  | nil => exact False.elim (nomatch σ (.vz))
                  | cons d' ds' => exact True.intro
          | succ i =>
              intro w z k
              rw [rebase]
              exact h (pull ρ w) (fun j => z (σ j)) (fun j => k (τ j))
  | arr a b ihA ihB =>
      intro l Ξ τ' μ τ'' v hv
      have q := h (ρ := compIndex ρ τ') (σ := fun i => μ (σ i))
        (fun j => τ'' (τ j)) v hv
      simpa [rebase, pull_comp] using q

def idIndex (n : Nat) : Index n n := fun i => some i

def olderIndex (n : Nat) : Index n (n+2) := fun i => older (some i)

theorem pull_id {n : Nat} (w : Row D n) : pull (idIndex n) w = w := by
  cases w with
  | mk mode slots =>
      change Row.mk mode (fun i => slots (point (idIndex n) i)) = Row.mk mode slots
      have hs : (fun i => slots (point (idIndex n) i)) = slots := by
        funext i
        cases i <;> rfl
      rw [hs]

theorem good_black {n : Nat} {Γ : Ctx} (a : Ty) :
    Good (L := L) a
      (fun (_ : Row D n) (_ : Assignment Counts Γ) (_ : Kappa) => black a) := by
  induction a generalizing n Γ with
  | atom i =>
      cases i with
      | zero =>
          refine ⟨(fun (_ : Row D n) (_ : Assignment Counts Γ) => black (O 0)),
            Data.con _, ?_⟩
          intro w z k
          rfl
      | succ i =>
          cases i with
          | zero =>
              cases Γ with
              | nil => exact Or.inl (fun _ _ _ => rfl)
              | cons d ds => exact True.intro
          | succ i =>
              intro w z k
              rfl
  | arr a b iha ihb =>
      intro m Δ ρ σ τ v hv
      simpa [rebase, black] using (ihb (n := m) (Γ := Δ))

theorem good_app {n : Nat} {Γ : Ctx} {a b : Ty}
    {f : Family D n Γ (a ⇒ b)} {v : Family D n Γ a}
    (hf : Good (L := L) (a ⇒ b) f) (hv : Good (L := L) a v) :
    Good (L := L) b (fun w z k => f w z k (v w z k)) := by
  have h := hf (ρ := idIndex n) (σ := fun i => i) (fun j => j) v hv
  simpa [rebase, pull_id] using h

abbrev TermEnv (D : Type) (n : Nat) (Γ Θ : Ctx) :=
  ∀ {a}, Var Θ a → Family D n Γ a

def interp {n : Nat} {Γ Θ : Ctx} {a : Ty}
    (η : TermEnv D n Γ Θ) (t : Tm Θ a) : Family D n Γ a :=
  fun w z k => eval dark (fun i => η i w z k) t

theorem fundamental {n : Nat} {Γ Θ : Ctx} {a : Ty}
    (t : Tm Θ a) (η : TermEnv D n Γ Θ)
    (hη : ∀ {b} (i : Var Θ b), Good (L := L) b (η i)) :
    Good (L := L) a (interp η t) := by
  induction t generalizing n Γ with
  | var i => exact hη i
  | @con Θ a i =>
      change Good (L := L) a (fun _ _ _ => black a)
      exact good_black (L := L) a
  | app f x ihf ihx =>
      exact good_app (ihf η hη) (ihx η hη)
  | @lam a Θ b t ih =>
      intro m Δ ρ σ τ v hv
      let η' : TermEnv D m Δ (a :: Θ) := fun {c} j =>
        match j with
        | Var.vz => v
        | Var.vs i => rebase (η i) ρ σ τ
      have hη' : ∀ {c} (j : Var (a :: Θ) c), Good (L := L) c (η' j) := by
        intro c j
        cases j with
        | vz => exact hv
        | vs i => exact good_rebase (hη i) ρ σ τ
      have hb := ih η' hη'
      have heq :
          (fun w z k => (rebase (interp η (.lam t)) ρ σ τ) w z k
            (v w z k)) = interp η' t := by
        funext w z k
        simp [interp, rebase, eval, η']
        have he :
            (fun {c} (i : Var (a :: Θ) c) =>
              (extend (v w z k)
                (fun {d} (j : Var Θ d) =>
                  η j (pull ρ w) (fun {q} (l : Var Γ q) => z (σ l))
                    (fun q => k (τ q)))) i) =
            (fun {c} (i : Var (a :: Θ) c) => (η' i) w z k) := by
          funext c i
          cases i with
          | vz => rfl
          | vs i => rfl
        rw [he]
      rw [heq]
      exact hb

end Matching.Adversary.Arena
