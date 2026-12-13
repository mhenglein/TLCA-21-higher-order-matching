import HeadLabels

/-! One equation witnesses all three leaf issues. Even in a smallest
    answer the argument to f may be a rigid variable or an arbitrary
    ground constant. Using the spare also minimizes the second count. -/
namespace Matching.Tally.LeafTies
open Examples Visibility Interpolation AtomPath AtomPath.Alternating

abbrev U := K ⇒ A
def left : Tm [U] A :=
  .app (.app (.con 5 : Tm _ (A ⇒ A ⇒ A)) (.app (.var .vz) (.lam (.con 1))))
    (.app (.var .vz) (.lam (.con 2)))

def side (i : Nat) : Tm [] A := .app (.con 0 : Tm _ U) (.lam (.con i))

def right : Tm [] A := .app (.app (.con 5 : Tm _ (A ⇒ A ⇒ A)) (side 1)) (side 2)
def trial : Problem := ⟨[U],A,left,right⟩

def want (i : Nat) := Code.app K (.con 0) (.lam (.con i))

def leafAt : Option Nat → Tm [B,K] B
  | none => .var .vz
  | some i => .con i

def answer (x : Option Nat) : Tm [] U :=
  .lam (.app (.con 0 : Tm _ U) (.lam (.app (.var (.vs .vz)) (leafAt x))))

def subAt (x : Option Nat) : Candidate trial := push (answer x) Matching.empty

theorem solves (x : Option Nat) : Solves trial (subAt x) := conv_iff.mpr rfl

theorem normal (x : Option Nat) : Normal (subAt x) := by
  intro a i
  change Var [U] a at i
  cases i with
  | vs i => cases i
  | vz =>
    have l : Long (leafAt x) := by cases x with
      | none => exact .base (.var _)
      | some i => exact .base (.con _)
    exact .lam (.base (.app (.con _) (.lam (.base (.app (.var _) l)))))

theorem inner_bound (t : Tm [K] K) (l : Long t)
    (p : viewAt t 1 = .lam (.con 1)) (q : viewAt t 2 = .lam (.con 2)) :
    2 ≤ heads (code t) := by
  cases l with
  | lam l =>
    cases l with
    | base h =>
      cases h with
      | var x => cases x with | vs x => cases x with | vs x => cases x
      | con i =>
        change Code.lam (.con i) = .lam (.con 1) at p
        change Code.lam (.con i) = .lam (.con 2) at q
        cases p; cases q
      | @app _ _ _ f u _ _ => exact Nat.add_le_add (positive (code f)) (positive (code u))

theorem body_bound (t : Tm [K] A) (l : Long t)
    (p : viewAt t 1 = want 1) (q : viewAt t 2 = want 2) : 3 ≤ heads (code t) := by
  cases l with
  | base h =>
    cases h with
    | var x => cases x with | vs x => cases x
    | con => cases p
    | @app _ _ _ f u hf hu =>
      rcases split_head f hf u with z | ⟨_,test⟩
      · obtain ⟨_,d⟩ := last z u 1
        obtain ⟨_,e⟩ := last z u 2
        obtain ⟨rfl,_,a⟩ := Code.app.inj (d.symm.trans p)
        have b := (Code.app.inj (e.symm.trans q)).2.2
        exact Nat.add_le_add (positive (code f)) (inner_bound u hu a b)
      · cases test.symm.trans p

theorem extra_min (c : Code) : heads c ≤ extra c + 1 := by
  induction c with
  | var | con => simp only [heads]; omega
  | lam _ ih => exact ih
  | app _ _ _ l h => simp only [heads,extra]; omega

theorem silent {Γ : Ctx} {a : Ty} (t : Tm Γ a)
    (z : extra (code t) < heads (code t)) (e f : Assignment Tree Γ) :
    eval rigid e t = eval rigid f t := by
  induction t with
  | var => exact False.elim (Nat.lt_irrefl 1 z)
  | con => rfl
  | lam t ih => exact funext (fun x => ih z (extend x e) (extend x f))
  | app u v l h =>
    have a := extra_min (code u)
    have b := extra_min (code v)
    simp only [code,heads,extra] at z
    rw [eval,eval,l (by omega) e f,h (by omega) e f]

theorem lower (σ : Sub [U] []) (l : Long (σ .vz)) (s : Solves trial σ) :
    4 ≤ heads (code (pack A σ)) ∧ 5 ≤ extra (code (pack A σ)) := by
  have h : pair 0 (eval rigid reflectVars (σ .vz) (sample 1) 0)
      (eval rigid reflectVars (σ .vz) (sample 2) 0) = pair 0 (want 1) (want 2) :=
    Conv.same_nf s
  have p := (Code.app.inj (Code.app.inj h).2.1).2.2
  have q := (Code.app.inj h).2.2
  generalize e : σ .vz = v at l p q
  cases l with
  | lam l =>
    rename_i t
    have a := body_bound t l p q
    have b : heads (code t) ≤ extra (code t) := by
      apply Nat.le_of_not_gt
      intro z
      have eq : viewAt t 1 = viewAt t 2 := congrFun (silent t z (env 1) (env 2)) 0
      cases p.symm.trans (eq.trans q)
    change 4 ≤ 1 + heads (code (ren (shift (a := U ⇒ A)) (σ .vz))) ∧
      5 ≤ 1 + extra (code (ren (shift (a := U ⇒ A)) (σ .vz))) + 1
    rw [(same_profile _ _ 0).1,ren_extra,e]
    simp only [code,heads,extra]
    omega

theorem minimum (x : Option Nat) : Least trial (pack A (subAt x)) := by
  refine ⟨⟨⟨subAt x,rfl,normal x⟩,(unpack trial.lhs _).trans (solves x)⟩,?_⟩
  rintro _ ⟨⟨σ,rfl,l⟩,s⟩
  have z := (lower σ (l .vz) ((unpack trial.lhs σ).symm.trans s)).1
  cases x <;> exact z

theorem tied (x : Option Nat) :
    Least trial (pack A (subAt x)) ∧
    mass (copies (B,x)) (subAt x) = 1 ∧ total (copies (B,x)) A (nf right) = 0 := by
  refine ⟨minimum x,?_,?_⟩
  · cases x with
    | none => rfl
    | some i =>
      change 0 + count _ closedRoles false (answer (some i)) = 1
      rw [counts]
      simp [answer,occurrences,leafAt,more,copies,A,B,U,K]
  · cases x <;> rfl

theorem spare_tie : Trimmed trial (pack A (subAt (some 0))) := by
  refine ⟨minimum _,?_⟩
  rintro _ ⟨⟨⟨σ,rfl,l⟩,s⟩,_⟩
  exact (lower σ (l .vz) ((unpack trial.lhs σ).symm.trans s)).2

end Matching.Tally.LeafTies
