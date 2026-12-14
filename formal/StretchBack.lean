import StretchSyntax

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open CompleteHead (Clean)

variable {Γ : Ctx} {m r i : Nat}

def package (p : Var Γ (G i r)) (w : Var Γ (Multi i r)) : Tm Γ (K i) :=
  .lam (.app (.var (.vs w)) (closeBlock (a := O i) r
    (.app (.var (raise (O i) r .vz))
      (feed (a := O i) (b := O i) (.var (raise (O i) r (.vs p)))
        (fun j => .var (Callback.bound (O i) r j))))))

def back (p : Var Γ (G i r)) (h : Var Γ (H i m)) : Tm Γ (Signal i r m) :=
  closeBlock (a := Multi i r) m (feed (a := K i) (b := O i)
    (.var (raise (Multi i r) m h))
      (fun j => package (raise (Multi i r) m p) (Callback.bound (Multi i r) m j)))

theorem eval_package (e : Assignment Tree Γ) (p : Var Γ (G i r)) (w : Var Γ (Multi i r)) :
    eval rigid e (package p w) =
      (fun q : Obj (D i) => e w (mkG i (fun z => q (runG (i := i) (e p) z)))) := by
  funext q
  unfold package
  rw (config := { transparency := .default }) [eval]
  dsimp only
  rw [eval,eval]
  apply congrArg (e w)
  apply vector_ext (a := O i) (b := O i) (m := r)
  intro z
  rw (config := { transparency := .default }) [eval_close,eval,eval_outer,eval_feed,eval_outer,mkG,poured]
  simp only [eval_inner]
  rfl

theorem package_clean (A : Sig) (p : Var Γ (G i r)) (w : Var Γ (Multi i r)) :
    Clean A true (package p w) := by
  have z := Callback.clean_feed (a := O i) (b := O i)
    (Γ := Block (O i) r (D i :: Γ))
    (f := .var (raise (O i) r (.vs p)))
    (v := fun j => .var (Callback.bound (O i) r j)) (A := A)
    ⟨.inl rfl,trivial⟩ (fun _ => ⟨.inr ⟨_,rfl⟩,trivial⟩)
  have g : Clean A true (Tm.app (.var (raise (O i) r (.vz : Var (D i :: Γ) (D i))))
      (feed (a := O i) (b := O i) (.var (raise (O i) r (.vs p)))
        (fun j => .var (Callback.bound (O i) r j)))) :=
    ⟨⟨.inr ⟨_,rfl⟩,.inl rfl,CompleteHead.at_atom z.1⟩,trivial,z.2⟩
  have c := Callback.clean_close (a := O i) (m := r) (Γ := D i :: Γ) g
  exact ⟨⟨.inr ⟨_,rfl⟩,.inl rfl,c.1⟩,trivial,c.2⟩

theorem back_clean (A : Sig) (p : Var Γ (G i r)) (h : Var Γ (H i m)) :
    Clean A false (back p h) := by
  have q := Callback.clean_feed (a := K i) (b := O i) (f := .var (raise (Multi i r) m h))
    (v := fun j => package (raise (Multi i r) m p) (Callback.bound (Multi i r) m j))
    (A := A) ⟨.inl rfl,trivial⟩ (fun _ => package_clean A _ _)
  have c := Callback.clean_close (a := Multi i r) (m := m) (Γ := Γ) (b := O i)
    (A := A) (t := feed (a := K i) (b := O i) (.var (raise (Multi i r) m h))
      (fun j => package (raise (Multi i r) m p) (Callback.bound (Multi i r) m j)))
      ⟨CompleteHead.at_atom q.1,q.2⟩
  exact ⟨CompleteHead.relaxed c.1,c.2⟩

end Matching.StretchOps
