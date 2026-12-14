import AdvSequential
import AdvHidden

/-! Repetition of the whole continuation fails to enforce sequential
choice. This counterprogram passes the three equations at the full
function type, for every pair of positive repeat counts. -/
namespace Matching.Adversary.Parallel

open Trim
open Hidden (B bit)

variable {Γ : Ctx} {a : Ty}

def repeatFun : Nat → Tm Γ U → Tm Γ o → Tm Γ o
  | 0, _, x => x
  | n+1, f, x => .app f (repeatFun n f x)

/-- An attempted code for divergence. Use n+2 repetitions to fail
all ordinary tests on positive numerals against one. -/
def stuck (n : Nat) : Tm Γ B :=
  .lam (.lam (.lam (.lam (repeatFun (n+2)
    (.app (.var (.vs (.vs (.vs .vz)))) (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))))
    (.var .vz)))))

/-- Freeze the endpoint x. Replace p by (fun h _ => p h x). -/
def freeze : Tm (o :: U :: C :: Γ) C :=
  .lam (.lam (.app (.app (.var (.vs (.vs (.vs (.vs .vz))))) (.var (.vs .vz)))
    (.var (.vs (.vs .vz)))))

def read (d : Bool) : Tm Γ (B ⇒ A) :=
  .lam (.lam (.lam (.lam (.app (.app (.app (.app (.var (.vs (.vs (.vs .vz))))
    (if d then one else freeze)) (if d then freeze else one)) (.var (.vs .vz))) (.var .vz)))))

abbrev sem (t : Tm [] a) := eval rigid reflectVars t

theorem read_bit (d e : Bool) :
    sem (read d) (sem (bit e)) = sem (control (d != e)) := by
  cases d <;> cases e <;> rfl

theorem eval_read (d : Bool) (e : Assignment Tree Γ) :
    eval rigid e (read d) = sem (read d) := by
  cases d <;> rfl

theorem read_stuck (d : Bool) (n : Nat) :
    sem (read d) (sem (stuck n)) = sem I := by
  funext m f x
  cases d <;> rfl

/-- R b c p q f = (read false b (read false c p)) ((read true b q) f). -/
def answer : Tm [] (B ⇒ B ⇒ B) :=
  .lam (.lam (.lam (.lam (.lam
    (.app (.app (.app (read false) (.var (.vs (.vs (.vs (.vs .vz))))))
      (.app (.app (read false) (.var (.vs (.vs (.vs .vz))))) (.var (.vs (.vs .vz)))))
      (.app (.app (.app (read true) (.var (.vs (.vs (.vs (.vs .vz)))))) (.var (.vs .vz)))
        (.var .vz)))))))

theorem action (b c : Obj B) (p q : Obj C) (f : Obj U) :
    sem answer b c p q f =
    sem (read false) b (sem (read false) c p) (sem (read true) b q f) := by
  change eval rigid reflectVars answer b c p q f = _
  simp only [answer,eval,eval_read,extend]

def responds (x : Tm [] (B ⇒ B ⇒ B)) (b c : Tm [] B) (d : Bool) :=
  Conv (.app (.app x b) c) (bit d)

theorem response {b c : Tm [] B} {d : Bool}
    (h : ∀ p q f, sem answer (sem b) (sem c) p q f = sem (bit d) p q f) :
    responds answer b c d := by
  apply conv_iff.mpr
  unfold nf
  rw [show eval rigid reflectVars (.app (.app answer b) c) =
    eval rigid reflectVars (bit d) from funext fun p => funext fun q => funext (h p q)]

theorem all_counts (m n : Nat) :
    responds answer (bit false) (stuck m) false ∧
    responds answer (stuck n) (bit false) false ∧
    responds answer (bit true) (bit true) true := by
  refine ⟨response ?_,response ?_,response ?_⟩ <;> intro p q f <;>
    simp only [action,read_bit,read_stuck] <;> rfl

end Matching.Adversary.Parallel
