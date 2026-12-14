import Group

/-! Expressions over local variables with holes at just one ground type.
Closed alphabet terms are allowed as constants. -/
namespace Matching.Group

open Rows CallCode

abbrev Env (P : Arena) (Γ : Ctx) := ∀ {a}, Var Γ a → D P a

abbrev Tape (P : Arena) (I : Type) := I → D P (O P)

inductive Expr (P : Arena) (I : Type) (Γ : Ctx) : Ty → Type where
  | hole (j : I) : Expr P I Γ (O P)
  | localVar {a : Ty} (j : Var Γ a) : Expr P I Γ a
  | atom {a : Ty} (t : Tm [] a) (p : Uses P.K t) : Expr P I Γ a
  | app {a b : Ty} (f : Expr P I Γ (a ⇒ b)) (x : Expr P I Γ a) : Expr P I Γ b

variable {P : Arena} {I J : Type} {a b : Ty} {Γ Δ : Ctx}

def nil (P : Arena) : Env P [] := fun j => nomatch j

def put (v : D P a) (e : Env P Γ) : Env P (a :: Γ)
  | _, .vz => v
  | _, .vs j => e j

def rest (e : Env P (a :: Γ)) : Env P Γ := fun j => e (.vs j)

theorem split (e : Env P (a :: Γ)) : @put P a Γ (e .vz) (rest e) = @e := by
  funext _ j
  cases j <;> rfl

def Expr.run : {a : Ty} → Expr P I Γ a → Tape P I → Env P Γ → D P a
  | _, .hole j, t, _ => t j
  | _, .localVar j, _, e => e j
  | _, .atom u p, _, _ => name u p
  | _, .app f x, t, e => ap (f.run t e) (x.run t e)

def Expr.closed (u : Expr P I [] a) (t : Tape P I) := u.run t (nil P)

def Expr.map (f : I → J) : {a : Ty} → Expr P I Γ a → Expr P J Γ a
  | _, .hole j => .hole (f j)
  | _, .localVar j => .localVar j
  | _, .atom t p => .atom t p
  | _, .app g x => .app (g.map f) (x.map f)

theorem Expr.remap (u : Expr P I Γ a) (f : I → J) (t : Tape P J) (e : Env P Γ) :
    (u.map f).run t e = u.run (fun j => t (f j)) e := by
  induction u with
  | app _ _ g v => simp only [map,run,g,v]
  | _ => rfl

theorem Expr.mono (u : Expr P I Γ a) {s t : Tape P I} {v w : Env P Γ} {r : Obs P}
    (m : ∀ j, Le r (s j) (t j)) (e : ∀ {b} (j : Var Γ b), Le r (v j) (w j)) :
    Le r (u.run s v) (u.run t w) := by
  induction u with
  | hole j => exact m j
  | localVar j => exact e j
  | atom => exact refl _ _
  | app _ _ l k => exact apply_le l k

theorem Expr.trio (u : Expr P I [] a) (r : Obs P) {s t v : Tape P I}
    (m : ∀ j, s j = t j ∨ s j = v j) :
    Trio r (u.closed s) (u.closed t) (u.closed v) := by
  induction u with
  | hole j => exact mixed (m j)
  | localVar j => cases j
  | atom => exact same _ _
  | app _ _ l k => exact l _ _ _ k

theorem Expr.paired (u : Expr P I [] a) (C : Closed) (s t : Tape P I) :
    Meet.Rel C P.F P.K P.h a (u.closed s).val (u.closed t).val (u.closed s).val := by
  induction u with
  | hole j => exact ⟨⟨(s j).property,(t j).property,(s j).property⟩,fun _ _ _ _ e => e⟩
  | localVar j => cases j
  | atom u p => exact Meet.self C P.fit (name (P := P) u p).property
  | app _ _ l k => exact l.2 _ _ _ k

end Matching.Group
