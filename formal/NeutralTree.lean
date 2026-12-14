import NeutralLink
import ForkProjection
import Positive

/-! The fixed order-five prefix and binary bodies in research/branches.md.
A body is curried over g₀ and all n triples. The evaluation equations
below hold in the separating frame of F a, on its entire carrier. -/
namespace Matching.Neutral.Branch

open Rows Star

abbrev O := Ty.atom 0
abbrev D := O ⇒ O
abbrev B := O ⇒ O ⇒ O
abbrev C := B ⇒ D ⇒ O ⇒ O
abbrev X := (C ⇒ O) ⇒ D ⇒ O

def tele : Nat → Ty
  | 0 => O
  | n+1 => B ⇒ D ⇒ O ⇒ tele n

theorem order : X.order = 5 := rfl

def first : Tm [] B := .lam (.lam (.var (.vs .vz)))
def second : Tm [] B := .lam (.lam (.var .vz))
def ident : Tm [] D := .lam (.var .vz)
def y : Tm [] (C ⇒ O) :=
  .lam (.app (.app (.app (.var .vz) (sub empty first))
    (.lam (.app (.app (.app (.var (.vs .vz)) (sub empty second)) (sub empty ident))
      (.var .vz)))) (.con 1))

def split : (n : Nat) → Tm [] (B ⇒ tele n ⇒ tele n ⇒ tele n)
  | 0 => .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz))))
  | n+1 =>
    let pass {Γ} (i : Var Γ (tele (n+1))) : Tm (O :: D :: B :: Γ) (tele n) :=
      .app (.app (.app (.var (.vs (.vs (.vs i)))) (.var (.vs (.vs .vz))))
        (.var (.vs .vz))) (.var .vz)
    .lam (.lam (.lam (.lam (.lam (.lam
      (.app (.app (.app (sub empty (split n)) (.var (.vs (.vs (.vs (.vs (.vs .vz)))))))
        (pass (.vs .vz))) (pass .vz)))))))

def nest : (n : Nat) → Tm [] ((C ⇒ O) ⇒ tele n ⇒ O)
  | 0 => .lam (.lam (.var .vz))
  | n+1 => .lam (.lam (.app (.var (.vs .vz))
      (.lam (.lam (.lam (.app
        (.app (sub empty (nest n)) (.var (.vs (.vs (.vs (.vs .vz))))))
        (.app (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))))
          (.var (.vs .vz))) (.var .vz))))))))

def fold (n : Nat) : Tm [] (tele n ⇒ O) := .app (nest n) y

inductive Path : Nat → Type where
  | nil : Path 0
  | step {n : Nat} (b : Bool) (s : Path n) : Path (n+1)
  deriving DecidableEq

def build : (n : Nat) → (Path n → Bool) → Tm [] (D ⇒ O ⇒ tele n)
  | 0, w =>
    let x := (Tm.app (.var (.vs .vz)) (.var .vz) : Tm [O,D] O)
    .lam (.lam (if w .nil then .app (.var (.vs .vz)) x else x))
  | n+1, w =>
    let l := build n (fun s => w (.step false s))
    let r := build n (fun s => w (.step true s))
    .lam (.lam (.lam (.lam (.lam
      (.app (.app (.app (sub empty (split n)) (.var (.vs (.vs .vz))))
          (.app (.app (sub empty l) (.var (.vs .vz))) (.var (.vs (.vs (.vs .vz))))))
        (.app (.app (sub empty r) (.var (.vs (.vs (.vs (.vs .vz)))))) (.var .vz)))))))

abbrev V := target.Value
abbrev A := V O
abbrev U (n : Nat) := V (tele n)
abbrev body (n : Nat) := Tm [] (D ⇒ tele n)
abbrev norm (n : Nat) := target.denote (fold n)
abbrev node (n : Nat) := target.denote (split n)
abbrev wval (n : Nat) (w : Path n → Bool) := target.denote (build n w)
abbrev lft := target.denote first
abbrev rgt := target.denote second
abbrev one := target.denote ident

variable {n : Nat} {a : Ty} {Γ : Ctx}

def tree (w : Path n → Bool) : body n :=
  .lam (.app (.app (sub empty (build n w)) (.var .vz)) (.con 1))

def answer (t : body n) : Tm [] X :=
  .lam (.lam (.app (.app (sub empty (nest n)) (.var (.vs .vz)))
    (.app (sub empty t) (.var .vz))))

def result (t : body n) : Tm [] O := .app (.app (answer t) y) (.con 2)

theorem closed (t : Tm [] a) (e : Assignment target.Base Γ) :
    eval target.interp e (sub empty t) = target.denote t := by
  rw [eval_sub]
  unfold Frame.denote
  congr 1
  funext _ j
  cases j

theorem solution (t : body n) :
    Conv (result t) sample.rhs ↔ norm n (target.denote t seed) = seed arg := by
  erw [← separates]
  let e : Assignment target.Base [D,C ⇒ O] := extend seed (extend (target.denote y) target.env)
  change eval target.interp e (sub empty (nest n)) (target.denote y)
    (eval target.interp e (sub empty t) seed) = _ ↔ _
  simp only [closed]
  rfl

theorem tree_eq (w : Path n → Bool) (g : V D) :
    target.denote (tree w) g = wval n w g arg := by
  change eval target.interp (extend g target.env) (sub empty (build n w)) g arg = _
  rw [closed]

theorem node_eq (q : V B) (l r : U (n+1)) (b : V B) (f : V D) (z : A) :
    node (n+1) q l r b f z = node n q (l b f z) (r b f z) := by
  change eval target.interp (extend z (extend f (extend b (extend r (extend l
    (extend q target.env)))))) (sub empty (split n)) q (l b f z) (r b f z) = _
  rw [closed]

theorem node_left (l r : U n) : node n lft l r = l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext b f z
    erw [node_eq,ih]

theorem node_right (l r : U n) : node n rgt l r = r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext b f z
    erw [node_eq,ih]

theorem fold_eq (u : U (n+1)) :
    norm (n+1) u = norm n (u lft (fun z => norm n (u rgt one z)) arg) := by
  change target.denote y
    (fun b f z => eval target.interp (extend z (extend f
      (extend b (extend u (extend (target.denote y) target.env)))))
      (sub empty (nest n)) (target.denote y) (u b f z)) = _
  simp only [closed]
  rfl

theorem build_eq (w : Path (n+1) → Bool) (g : V D) (v : A) (q : V B) (f : V D) (z : A) :
    wval (n+1) w g v q f z = node n q
      (wval n (fun s => w (.step false s)) f v)
      (wval n (fun s => w (.step true s)) g z) := by
  let e : Assignment target.Base [O,D,B,O,D] := extend (a := O) z (extend (a := D) f (extend (a := B) q (extend (a := O) v
    (extend (a := D) g (target.env (Γ := []))))))
  change eval target.interp e (sub empty (split n)) q
    (eval target.interp e (sub empty (build n (fun s => w (.step false s)))) f v)
    (eval target.interp e (sub empty (build n (fun s => w (.step true s)))) g z) = _
  simp only [closed]

end Matching.Neutral.Branch
