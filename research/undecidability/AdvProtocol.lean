import AdvGraph
import AdvCounter

/-! # The interface between control and data -/

/-! Worlds for two-sorted control. All modes share the same set of
slot names. One distinguished name denotes the first, expendable supply.
A formal parameter at data type can receive only a pure expression. -/
namespace Matching.Adversary.Arena

open Trim
open Powers (Model dark Counts nil)

inductive Mode (D : Type)
  | high | low | kill | mix
  | same (i : D) | group (i : D)
  | game (i : Bool)
  deriving DecidableEq

structure Row (D : Type) (n : Nat) where
  mode : Mode D
  slots : Env D n

abbrev Index (n m : Nat) := Fin n → Name m

variable {D : Type} {n m l : Nat} {Γ : Ctx} {a b T : Ty}

def point (ρ : Index n m) : Name n → Name m
  | none => none
  | some i => ρ i

def pull (ρ : Index n m) (w : Row D m) : Row D n :=
  ⟨w.mode,w.slots ∘ point ρ⟩

def more (w : Row D n) (p : D × D) : Row D (n+2) :=
  ⟨w.mode,bind w.slots p⟩

def Pure : Ty → Prop
  | .atom i => i = 0
  | .arr a b => Pure a ∧ Pure b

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

abbrev Ans := O 1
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
