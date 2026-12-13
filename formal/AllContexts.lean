import PartialTarget
import Separation

/-! For one fixed solution we can test a component in every left
    term giving the prescribed target. A finite list detects all
    differences between cuts. The list does not have to be found. -/
namespace Matching.Frontier

open TargetAlphabet
abbrev Trial (P : Problem) := Tm P.unknowns P.result
def Works (P : Problem) (σ : Candidate P) (v : Trial P) := nf (sub σ v) = nf P.rhs

def varying (P : Problem) (σ : Candidate P) {a : Ty} (x : Var P.unknowns a)
    (v : Trial P) : Scope (alphabet P) [] a :=
  focus { P with lhs := v } σ x

variable {P : Problem} {σ : Candidate P} {a : Ty} {x : Var P.unknowns a}
  {v : Trial P} {t u : Tm [] a} {K : Sig} {Γ : Ctx}

theorem reaches (h : Works P σ v) (x : Var P.unknowns a) :
    (varying P σ x v).see (σ x) = nf P.rhs := by
  change nf (sub (put σ x (σ x)) v) = _
  rw [put_self]
  exact h

def silent (K : Sig) (a : Ty) : Scope K [] a where
  see _ := .con (marker K)
  move _ := .same _
  congr _ := rfl

def join (C D : Scope K Γ a) : Scope K Γ a where
  see t := .app (.atom 0) (C.see t) (D.see t)
  move h := .app _ (C.move h) (D.move h)
  congr h := congr (congrArg (Code.app _) (C.congr h)) (D.congr h)

def batch (P : Problem) (σ : Candidate P) (x : Var P.unknowns a) :
    List (Trial P) → Scope (alphabet P) [] a
  | [] => silent _ _
  | v :: vs => join (varying P σ x v) (batch P σ x vs)

theorem equal_batch (P : Problem) (σ : Candidate P) (x : Var P.unknowns a)
    (vs : List (Trial P)) (t u : Tm [] a) :
    (batch P σ x vs).see t = (batch P σ x vs).see u ↔
      ∀ v ∈ vs, (varying P σ x v).see t = (varying P σ x v).see u := by
  induction vs with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => rfl⟩
  | cons v vs h =>
    change Code.app _ _ _ = Code.app _ _ _ ↔ _
    rw [Code.app.injEq,h,List.forall_mem_cons]
    simp

def size (P : Problem) := score (marker (alphabet P)) (nf P.rhs) + 1

theorem score_batch (x : Var P.unknowns a) {vs : List (Trial P)}
    (h : ∀ v ∈ vs, Works P σ v) :
    score (marker (alphabet P)) ((batch P σ x vs).see (σ x)) = vs.length * size P := by
  induction vs with
  | nil => simp [batch,silent,score]
  | cons v vs ih =>
    have e := reaches (h v List.mem_cons_self) x
    have d := ih (fun v p => h v (List.mem_cons_of_mem _ p))
    rw [batch]
    change score _ (.app _ _ _) = _
    rw [score,e,d,List.length_cons,Nat.succ_mul,size]
    omega

def table (P : Problem) := model (marker (alphabet P)) (nf P.rhs)
def pairs (P : Problem) (a : Ty) :=
  let A := (table P).table a
  A.product A

def Rated (P : Problem) (σ : Candidate P) (x : Var P.unknowns a) (u : Tm [] a) :=
  Below (marker (alphabet P)) u (σ x)

def Separates (P : Problem) (σ : Candidate P) (x : Var P.unknowns a)
    (z : (table P).Value a × (table P).Value a) (v : Trial P) :=
  Works P σ v ∧ ∃ t u, Rated P σ x t ∧ Rated P σ x u ∧
    (table P).denote t = z.1 ∧ (table P).denote u = z.2 ∧
    (varying P σ x v).see t ≠ (varying P σ x v).see u

theorem partial_read (h : Works P σ v) (p : Rated P σ x t) :
    (table P).observe (sub (put σ x t) v) = some ((varying P σ x v).see t) := by
  apply observes
  have z := (varying P σ x v).move p
  rwa [reaches h] at z

theorem distinguishes (h : Separates P σ x ((table P).denote t,(table P).denote u) v)
    (l : Rated P σ x t) (r : Rated P σ x u) :
    (varying P σ x v).see t ≠ (varying P σ x v).see u := by
  obtain ⟨w,f,g,p,q,e,d,ne⟩ := h
  have eq := substitute (table P) σ x v (show (table P).denote f = (table P).denote t from e)
  have eq' := substitute (table P) σ x v (show (table P).denote g = (table P).denote u from d)
  rw [partial_read w p,partial_read w l] at eq
  rw [partial_read w q,partial_read w r] at eq'
  rwa [Option.some.inj eq, Option.some.inj eq'] at ne

def Complete (P : Problem) (σ : Candidate P) (x : Var P.unknowns a)
    (ws : List (Trial P)) :=
  (∀ w ∈ ws, Works P σ w) ∧ ∀ v, Works P σ v →
    Detect (varying P σ x v) (batch P σ x ws) (σ x)

theorem finite (P : Problem) (σ : Candidate P) (x : Var P.unknowns a) :
    ∃ ws, ws.length ≤ (pairs P a).rows.length ∧ Complete P σ x ws := by
  obtain ⟨ws,l,g,h⟩ := Positive.sample (pairs P a).rows (Separates P σ x)
  refine ⟨ws,l,fun w p => ?_,?_⟩
  · obtain ⟨_,q⟩ := g w p
    exact q.1
  intro v good t u p q e
  apply Classical.byContradiction
  intro ne
  obtain ⟨w,k,z⟩ := h ((table P).denote t,(table P).denote u)
    ((pairs P a).covers _) ⟨v,good,t,u,p,q,rfl,rfl,ne⟩
  exact distinguishes z p q ((equal_batch P σ x ws t u).mp e w k)

end Matching.Frontier
