import Exposure

/-! If the same first argument occurs at every use of an unknown,
    try naming the result of that call by a smaller unknown. The only
    criterion for accepting a proposal is an open conversion check. -/
namespace Matching.Exposure

variable {Γ Δ : Ctx} {a b c : Ty} {P : Problem} {n : Nat} {r : Bool}

structure Proposal (Γ : Ctx) where
  types : Ctx
  drop : Sub Γ types
  insert : Sub types Γ

def smaller (v : Tm Γ a) (p : Proposal Γ) := shorten (normal (sub p.drop v))

def valid (v : Tm Γ a) (p : Proposal Γ) := check (sub p.insert (smaller v p)) v

theorem transfer {v : Tm Γ a} {w : Tm Δ a} {t : Tm [] a} {σ : Sub Γ Δ}
    (e : Conv (sub σ v) w) (s : Solvable (Focus.problem w t)) :
    Solvable (Focus.problem v t) := by
  obtain ⟨τ,h⟩ := s
  have z := (e.subst τ).trans h
  erw [sub_sub] at z
  exact ⟨_,z⟩

theorem specialize {v : Tm Γ a} {p : Proposal Γ} (t : Tm [] a) (h : valid v p = true) :
    Solvable (Focus.problem (smaller v p) t) ↔ Solvable (Focus.problem v t) :=
  ⟨transfer ((correct (sub p.drop v)).1.trans (shortening _)),transfer (check_iff.mp h)⟩

/-- Fill all variables in a proposed argument with spares. A parameter
    that actually matters may cause this guess to fail validation. -/
def first (a : Ty) (j : Nat) : {Γ : Ctx} → {c : Ty} → Tm Γ c → Option (Tm [] a)
  | _,_,.var _ | _,_,.con _ => none
  | _,_,.lam v => first a j v
  | _,_,@Tm.app _ d _ f x =>
    match f with
    | .var i => if h : d = a then
        if i.level = j then some (h ▸ sub Focus.defaults x) else first a j x
      else first a j x
    | _ => first a j f <|> first a j x

def discardFirst (Γ : Ctx) (a b : Ty) (x : Tm [] a) : Proposal ((a ⇒ b) :: Γ) :=
  ⟨b :: Γ,push (.lam (.var (.vs .vz))) (fun i => .var (.vs i)),
    push (.app (.var .vz) (sub empty x)) (fun i => .var (.vs i))⟩

def lift (a : Ty) (p : Proposal Γ) : Proposal (a :: Γ) :=
  ⟨a :: p.types,slift p.drop,slift p.insert⟩

def proposals (v : Tm Δ c) : (Γ : Ctx) → List (Proposal Γ)
  | [] => []
  | .atom i :: Γ => (proposals v Γ).map (lift (.atom i))
  | (d ⇒ b) :: Γ =>
    discardFirst Γ d b ((first d Γ.length v).getD (spare [] d)) ::
      (proposals v Γ).map (lift (d ⇒ b))

def step (P : Problem) : Option Problem :=
  let v := shorten (normal P.lhs)
  ((proposals v P.unknowns).find? (valid P.lhs)).map fun p =>
    Focus.problem (smaller P.lhs p) P.rhs

theorem step_iff {Q : Problem} (e : step P = some Q) : Solvable Q ↔ Solvable P := by
  obtain ⟨p,m,rfl⟩ := Option.map_eq_some_iff.mp e
  exact specialize _ (List.find?_some m)

def repeatStep : Nat → Problem → Problem
  | 0, P => P
  | k+1, P =>
    match step P with
    | some Q => repeatStep k Q
    | none => P

theorem repeat_iff (n : Nat) (P : Problem) : Solvable (repeatStep n P) ↔ Solvable P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [repeatStep]
    split
    · next e => exact (ih _).trans (step_iff e)
    · rfl

def prepare (P : Problem) := repeatStep (P.unknowns.map Ty.arity).sum P

theorem prepare_iff : Solvable (prepare P) ↔ Solvable P := repeat_iff _ _

def eligible (P : Problem) := ready (prepare P) || accepts (prepare P)

theorem complete (h : eligible P = true) : solve (prepare P) = true ↔ Solvable P :=
  (decision ((Bool.or_eq_true _ _ |>.mp h).elim ready_accepts id)).trans prepare_iff

def try? (P : Problem) (n : Nat) :=
  if eligible P then some (solve (prepare P)) else answer? P n

theorem result (e : try? P n = some r) : r = true ↔ Solvable P := by
  rw [try?] at e
  split at e
  · next h => cases e; exact complete h
  · exact verdict e

theorem keeps (e : Project.answer? P n = some r) : try? P n = some r := by
  rw [try?]
  split
  · next h => exact congrArg some (Bool.eq_iff_iff.mpr ((complete h).trans (Project.verdict e).symm))
  · exact retains e

end Matching.Exposure
