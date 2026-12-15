import AdvGraph
import AdvCounter

/-! # Extracting a common plan from any typed substitution -/

/-! A formal parameter at data type can receive only a pure expression. -/
namespace Matching.Adversary.Arena

open Trim
open Powers (Model dark Counts nil)

variable {D : Type} {n m l : Nat} {Γ : Ctx} {a b T : Ty}

structure Language (D : Type) where
  atom : {n : Nat} → (a : Ty) → (Row D n → Model a) → Prop
  reindex : ∀ {n m a} {v : Row D n → Model a}, atom a v → ∀ ρ : Index n m,
    atom a (fun w => v (pull ρ w))

abbrev Value (D : Type) (n : Nat) (Γ : Ctx) (a : Ty) :=
  Row D n → Assignment Counts Γ → Model a

inductive Data (L : Language D) : {n : Nat} → {Γ : Ctx} → (a : Ty) → Value D n Γ a → Prop
  | var {n : Nat} {Γ : Ctx} {a : Ty} (i : Var Γ a) :
      Data (n := n) L a (fun _ e => e i)
  | con {n : Nat} {Γ : Ctx} (a : Ty) :
      Data (n := n) (Γ := Γ) L a (fun _ _ => Powers.black a)
  | atom {n : Nat} {Γ : Ctx} {a : Ty} {v : Row D n → Model a} :
      L.atom a v → Data (Γ := Γ) L a (fun w _ => v w)
  | app {n : Nat} {Γ : Ctx} {a b : Ty} {f : Value D n Γ (a ⇒ b)} {x : Value D n Γ a} :
      Data L (a ⇒ b) f → Data L a x → Data L b (fun w e => f w e (x w e))
  | lam {n : Nat} {Γ : Ctx} {a b : Ty} {v : Value D n (a :: Γ) b} :
      Data L b v → Data (Γ := Γ) L (a ⇒ b) (fun w e x => v w (extend x e))

def Term (L : Language D) (a : Ty) (v : Row D n → Model a) :=
  Data (Γ := []) L a (fun w _ => v w)

abbrev Obs := A ⇒ Ans
abbrev Out := Obs ⇒ Ans
abbrev Halt (T : Ty) := T ⇒ Out
abbrev Child (T : Ty) := T ⇒ T ⇒ Out
abbrev Step (T : Ty) := T ⇒ T ⇒ Child T ⇒ Out
abbrev Goal (T : Ty) := T ⇒ Halt T ⇒ Step T ⇒ Step T ⇒ Step T ⇒ Out

structure Engine (D : Type) (T : Ty) where
  token : Mode D → D → Model T
  done : Mode D → D → Model T → Model A
  join : Mode D → D → Act → Model T → Model T → (D × D → Model A) → Model A
  action : Mode D → D → Act → Model (Step T)
  returns : ∀ r g a s t h k (v : D × D → Model A),
    (∀ p (c : Model Obs), h (token r p.1) (token r p.2) c = c (v p)) →
    action r g a s t h k = k (join r g a s t v)
  escapes : ∀ r g a s t h k (y : Model Ans),
    (∀ c : Model Obs, h (token r g) (token r g) c = y) → action r g a s t h k = y

structure Valid (L : Language D) (e : Engine D T) : Prop where
  pure : Pure T
  token : ∀ {n} (j : Name n), L.atom T (fun w => e.token w.mode (w.slots j))
  done : ∀ {n} {s : Row D n → Model T}, Term L T s →
    L.atom A (fun w => e.done w.mode (w.slots none) (s w))
  join : ∀ {n} {s t : Row D n → Model T} {u : Row D (n+2) → Model A}, Term L T s →
    Term L T t → Term L A u → ∀ a,
    L.atom A (fun w => e.join w.mode (w.slots none) a (s w) (t w) (fun p => u (more w p)))

def execute (e : Engine D T) (x : Model (Goal T)) (w : Row D 1) : Model Out :=
  let g := w.slots none
  let h : Model (Halt T) := fun t k => k (e.done w.mode g t)
  x (e.token w.mode (w.slots (some 0))) h (e.action w.mode g (.put true))
    (e.action w.mode g (.put false)) (e.action w.mode g .get)

def Extracts (L : Language D) (e : Engine D T) (x : Tm [] (Goal T)) :=
  (∀ w (k : Model Obs), execute e (eval dark nil x) w k = none) ∨
  ∃ u, Term (n := 1) L A u ∧ ∀ w (k : Model Obs), execute e (eval dark nil x) w k = k (u w)

end Matching.Adversary.Arena

/-! The control argument is independent of the queue reduction.
The relation records data expressions at atom 0 and a single observer exit at atom 1. -/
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

/-! At any type made solely from the data atom, the logical relation
is exactly realization by an expression independent of the observers.
A fresh data variable tests the arrow in the forward direction. -/
namespace Matching.Adversary.Arena

open Powers (Model Counts)
variable {D : Type} {L : Language D}

theorem pure_iff {n : Nat} {Γ : Ctx} {a : Ty} (ha : Pure a) {f : Family D n Γ a} :
    Good (L := L) a f ↔ ∃ v : Value D n Γ a, Data L a v ∧ ∀ w z k, f w z k = v w z := by
  induction a generalizing Γ n with
  | atom i =>
    change i = 0 at ha
    subst i
    rfl
  | arr a b p q =>
    constructor
    · intro h
      let x : Family D n (a :: Γ) a := fun _ z _ => z .vz
      have g : Good (L := L) a x := (p ha.1).mpr ⟨_,.var .vz,fun _ _ _ => rfl⟩
      have r := h (idIndex n) shift id x g
      obtain ⟨v,s,k⟩ := (q ha.2).mp r
      refine ⟨_,.lam s,?_⟩
      intro w z l
      funext y
      have m := k w (extend (a := a) y z) l
      simp only [rebase,pull_id] at m
      exact m
    · rintro ⟨v,s,k⟩
      intro m Δ ρ σ τ x h
      obtain ⟨y,u,l⟩ := (p ha.1).mp h
      apply (q ha.2).mpr
      refine ⟨_,.app (data_rebase s ρ σ) u,?_⟩
      intro w z c
      exact congr (k _ _ _) (l _ _ _)

end Matching.Adversary.Arena

/-! The child interface. At the pair of ghost inputs one permitted
exit skips the continuation. The other exit has one data expression
covering every possible input pair. -/
namespace Matching.Adversary.Arena

open Trim
open Powers (Model dark Counts nil)
variable {D : Type} {n m : Nat} {Γ Δ : Ctx} {T a b : Ty}
  {L : Language D} {e : Engine D T}

def ChildCases (L : Language D) (e : Engine D T) (h : Family D n [] (Child T)) :=
  (∃ y : Family D n [] Ans, Good (L := L) Ans y ∧ ∀ w z k (c : Model Obs),
    h w z k (e.token w.mode (w.slots none)) (e.token w.mode (w.slots none)) c = y w z k) ∨
  (∃ u : Row D (n+2) → Model A, Term L A u ∧ ∀ w z k (i : D × D) (c : Model Obs),
    h w z k (e.token w.mode i.1) (e.token w.mode i.2) c = c (u (more w i)))

theorem empty_env (z : Assignment Counts []) : @Eq (Assignment Counts []) z nil := by
  funext _ i
  cases i

theorem as_term (p : Pure a) {v : Family D n [] a} (h : Good (L := L) a v) :
    ∃ s : Row D n → Model a, Term L a s ∧ ∀ w z k, v w z k = s w := by
  obtain ⟨s,u,l⟩ := (pure_iff p).mp h
  have r : (fun w (_ : Assignment Counts []) => s w nil) = s := by
    funext w z
    exact congrArg (fun t : Assignment Counts [] => s w t) (empty_env z).symm
  refine ⟨fun w => s w nil,?_,?_⟩
  · unfold Term
    rw [r]
    exact u
  · intro w z k
    rw [l,empty_env z]

theorem good_primitive (p : Pure a) {s : Row D n → Model a} (h : L.atom a s) :
    Good (L := L) (Γ := Γ) a (fun w _ _ => s w) :=
  (pure_iff p).mpr ⟨_,.atom h,fun _ _ _ => rfl⟩

theorem pure_answer : Pure A := by
  have c : Pure C := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  exact ⟨c,c⟩

theorem good_token (p : Valid L e) (j : Name n) :
    Good (L := L) (Γ := Γ) T (fun w _ _ => e.token w.mode (w.slots j)) :=
  good_primitive p.pure (p.token _)

theorem good_observer (i : Nat) :
    Good (L := L) (n := n) (Γ := Γ) Obs (fun _ _ k => k i) := by
  intro m Δ ρ σ τ v h
  cases Δ with
  | cons => exact True.intro
  | nil =>
    obtain ⟨s,u,l⟩ := as_term pure_answer h
    exact Or.inr ⟨τ i,s,u,fun w z k => congrArg (k (τ i)) (l w z k)⟩

/-! Supply two new registers and a new observer, then read the single
uniform exit. Returning through the fresh observer gives a data term
for every pair. Any older exit can be specialized at the ghost pair. -/
def ghostIndex (n : Nat) : Index (n+2) n :=
  Queue.extendBy none (Queue.extendBy none some)

def pushObs (c : Model Obs) (k : Kappa) : Kappa
  | 0 => c
  | i+1 => k i

theorem ghost_pair (w : Row D n) :
    pull (ghostIndex n) w = more w (w.slots none,w.slots none) := by
  unfold pull more
  congr 1
  funext j
  rcases j with _|j
  · rfl
  cases j using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem ghost_term {u : Row D (n+2) → Model A} (q : Term L A u) :
    Term L A (fun w => u (more w (w.slots none,w.slots none))) := by
  have p := data_rebase q (ghostIndex n) (fun i => i)
  simp only [ghost_pair] at p
  exact p

def probeChild (e : Engine D T) (h : Family D n [] (Child T)) : Family D (n+2) [] Ans :=
  fun w z k => h (pull (olderIndex n) w) z (fun i => k (i+1))
    (e.token w.mode (w.slots (some 0))) (e.token w.mode (w.slots (some 1))) (k 0)

theorem probe_good (p : Valid L e) {h : Family D n [] (Child T)}
    (q : Good (L := L) (Child T) h) :
    Good (L := L) Ans (probeChild e h) := by
  exact good_app (good_app (good_app
    (good_rebase (a := Child T) (f := h) (L := L) q (olderIndex n)
      (Δ := []) (fun i => i) Nat.succ)
    (good_token p (some 0))) (good_token p (some 1))) (good_observer 0)

theorem probe_eval (h : Family D n [] (Child T)) (w : Row D n) (z) (k) (i : D × D)
    (c : Model Obs) :
    probeChild e h (more w i) z (pushObs c k) =
      h w z k (e.token w.mode i.1) (e.token w.mode i.2) c := by
  rw [probeChild,forget_pair]
  rfl

theorem child_cases (p : Valid L e) {h : Family D n [] (Child T)}
    (q : Good (L := L) (Child T) h) : ChildCases L e h := by
  rcases probe_good p q with b|⟨j,u,c,b⟩
  · refine Or.inl ⟨fun _ _ _ => none,Or.inl (fun _ _ _ => rfl),?_⟩
    intro w z k f
    exact (probe_eval (e := e) h w z k (w.slots none,w.slots none) f).symm.trans (b _ _ _)
  · cases j with
    | zero =>
      refine Or.inr ⟨u,c,?_⟩
      intro w z k i f
      exact (probe_eval (e := e) h w z k i f).symm.trans (b _ _ _)
    | succ j =>
      refine Or.inl ⟨fun w _ k => k j (u (more w (w.slots none,w.slots none))),
        Or.inr ⟨j,_,ghost_term (u := u) c,fun _ _ _ => rfl⟩,?_⟩
      intro w z k f
      exact (probe_eval (e := e) h w z k (w.slots none,w.slots none) f).symm.trans (b _ _ _)

/-! At the final answer atom the data context is empty. Each actual
argument is now a closed expression, so the board's two closure rules
can be applied. An escape instead preserves the earlier answer. -/
def ChildLaw (L : Language D) (e : Engine D T) :=
  ∀ {n} {h : Family D n [] (Child T)}, Good (L := L) (Child T) h → ChildCases L e h

theorem done_application (p : Valid L e)
    {s : Family D n [] T} {k : Family D n [] Obs}
    (hs : Good (L := L) T s) (hk : Good (L := L) Obs k) :
    Good (L := L) Ans (fun w z l =>
      k w z l (e.done w.mode (w.slots none) (s w z l))) := by
  obtain ⟨x,a,b⟩ := as_term p.pure hs
  simp only [b]
  exact good_app hk (good_primitive (Γ := []) pure_answer (p.done a))

theorem join_application (p : Valid L e) (a : Act)
    {s t : Family D n [] T} {k : Family D n [] Obs} {u : Row D (n+2) → Model A}
    (hs : Good (L := L) T s) (ht : Good (L := L) T t) (hk : Good (L := L) Obs k)
    (hu : Term L A u) :
    Good (L := L) Ans (fun w z l => k w z l
      (e.join w.mode (w.slots none) a (s w z l) (t w z l) (fun i => u (more w i)))) := by
  obtain ⟨x,b,c⟩ := as_term p.pure hs
  obtain ⟨y,d,f⟩ := as_term p.pure ht
  simp only [c,f]
  exact good_app hk (good_primitive (Γ := []) pure_answer (p.join b d hu a))

theorem action_application (p : Valid L e) (a : Act)
    {s t : Family D n [] T} {h : Family D n [] (Child T)} {k : Family D n [] Obs}
    (hs : Good (L := L) T s) (ht : Good (L := L) T t) (hh : ChildCases L e h)
    (hk : Good (L := L) Obs k) :
    Good (L := L) Ans (fun w z l => e.action w.mode (w.slots none) a
      (s w z l) (t w z l) (h w z l) (k w z l)) := by
  rcases hh with ⟨y,g,q⟩|⟨u,r,q⟩
  · have m : (fun w z l => e.action w.mode (w.slots none) a
        (s w z l) (t w z l) (h w z l) (k w z l)) = y :=
      funext fun w => funext fun z => funext fun l => e.escapes _ _ _ _ _ _ _ _ (q w z l)
    rw [m]
    exact g
  · have m : (fun w z l => e.action w.mode (w.slots none) a
        (s w z l) (t w z l) (h w z l) (k w z l)) =
        (fun w z l => k w z l (e.join w.mode (w.slots none) a
          (s w z l) (t w z l) (fun i => u (more w i)))) :=
      funext fun w => funext fun z => funext fun l => e.returns _ _ _ _ _ _ _ _ (q w z l)
    rw [m]
    exact join_application p a hs ht hk r

/-! Control application commutes with all three extensions. A renaming
of registers preserves the distinguished slot used for the first call. -/
theorem good_stop (p : Valid L e) :
    Good (L := L) (n := n) (Γ := Γ) (Halt T)
      (fun w _ _ s k => k (e.done w.mode (w.slots none) s)) := by
  intro m Δ ρ σ τ s h j Θ f g l k q
  cases Θ with
  | cons => exact True.intro
  | nil => exact done_application p (good_rebase h f g l) q

theorem good_step (p : Valid L e) (c : ChildLaw L e) (a : Act) :
    Good (L := L) (n := n) (Γ := Γ) (Step T)
      (fun w _ _ => e.action w.mode (w.slots none) a) := by
  intro m Δ ρ σ τ s hs
  intro j Θ r u v t ht
  intro l Ξ f g x h hh
  intro i Φ b d y k hk
  cases Φ with
  | cons => exact True.intro
  | nil =>
    exact action_application p a
      (good_rebase (good_rebase (good_rebase hs r u v) f g x) b d y)
      (good_rebase (good_rebase ht f g x) b d y)
      (c (h := rebase h b d y) (good_rebase (a := Child T) (f := h) (L := L) hh b d y)) hk

theorem good_witness (x : Tm [] (Goal T)) :
    Good (L := L) (n := n) (Γ := Γ) (Goal T) (fun _ _ _ => eval dark nil x) :=
  fundamental (L := L) (n := n) (Γ := Γ) x
    (fun i _ _ _ => nil i) (fun i => nomatch i)

theorem good_execution (p : Valid L e) (c : ChildLaw L e) (x : Tm [] (Goal T)) :
    Good (L := L) (Γ := []) Ans
      (fun w _ k => execute e (eval dark nil x) w (k 0)) := by
  have a : Good (L := L) (n := 1) (Γ := []) (Goal T) (fun _ _ _ => eval dark nil x) :=
    good_witness x
  exact good_app (good_app (good_app (good_app (good_app (good_app a
    (good_token p (some 0))) (good_stop p)) (good_step p c (.put true)))
    (good_step p c (.put false))) (good_step p c .get)) (good_observer 0)

theorem extracts (p : Valid L e) (c : ChildLaw L e) (x : Tm [] (Goal T)) :
    Extracts L e x := by
  rcases good_execution p c x with k|⟨i,v,h,k⟩
  · exact Or.inl (fun w f => k w nil (fun _ => f))
  · exact Or.inr ⟨v,h,fun w f => k w nil (fun _ => f)⟩

/-! The control theorem is uniform in the data language and the
implementation of the four commands. It applies to all witness terms. -/
theorem extract_control (p : Valid L e) (x : Tm [] (Goal T)) :
    Extracts L e x :=
  extracts p (fun h => child_cases p h) x

end Matching.Adversary.Arena
