import ChoiceGates

/-! Reentry changes a local function from identity to a constructor.
Lifting it across another call can lose the target, even though
the whole test and the separate head probes all look neutral. -/
namespace Matching.Choice

open Examples
open Counting (D H)

abbrev Block := D ⇒ D ⇒ A
abbrev Triple := D ⇒ D ⇒ D ⇒ A

def outerCall : Tm Γ (Block ⇒ A) :=
  .lam (.app (.app (.var .vz) (.lam (.var .vz)))
    (.lam (.app (.app (.var (.vs .vz)) (.con 1)) (.lam (.var .vz)))))

def once : Tm Γ H := .lam (.app (.var .vz) (.lam (.var .vz)))

def twice : Tm Γ H :=
  .lam (.app (.var .vz) (.lam (.app (.var (.vs .vz)) (.lam (.var .vz)))))

def nested (y : Tm [D,D,Triple] H) : Tm [Triple] A :=
  .app outerCall (.lam (.lam (.app y
    (.lam (.app (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))))
      (.var (.vs .vz))) (.var .vz))))))

def env : Frame Triple [Triple] := fun j => match j with
  | .vz => .ask
  | .vs i => nomatch i

def before (y : Tm [D,D,Triple] H) : Row Triple := ⟨env,nested y,0⟩

def raised (y : Tm [D,D] H) : Tm [] A :=
  .app outerCall (.lam (.lam (.app (.var (.vs .vz))
    (.app y (.lam (.app (.var .vz) (.app (.var (.vs .vz)) (.con 0))))))))

def original : Tm [] Triple :=
  .lam (.lam (.lam (.app (.var (.vs (.vs .vz)))
    (.app (.var .vz) (.app (.var (.vs .vz)) (.con 0))))))

def probeOne (s : Spine) : Obj Triple := fun r _ _ => r s
def probeTwo (s : Spine) : Obj Triple := fun _ h _ => h s
def probeThree (s : Spine) : Obj Triple := fun _ _ q => q s

def free (r : Row Triple) :=
  Open r ∧ ∀ s, r.read (probeOne s) = s 0 ∧ r.read (probeTwo s) = s 0 ∧
    r.read (probeThree s) = s 0

theorem probes : free (before once) ∧ free (before twice) :=
  ⟨⟨⟨⟨_,rfl,rfl⟩,fun _ => rfl⟩,fun _ => ⟨rfl,rfl,rfl⟩⟩,
    ⟨⟨⟨_,rfl,rfl⟩,fun _ => rfl⟩,fun _ => ⟨rfl,rfl,rfl⟩⟩⟩

def oneF := Code.app A (.con 1) (.con 0)
def twoF := Code.app A (.con 1) oneF

theorem b_once : (before once).read (mean original) = oneF := rfl
theorem b_twice : (before twice).read (mean original) = twoF := by
  simp only [before,Row.read,observe,nested,outerCall,twice,mean,original,eval,extend,data,env,
    val,rigid,bridge,D,A,twoF,oneF]
  rfl
theorem a_once : nf (raised once) = oneF := rfl
theorem a_twice : nf (raised twice) = oneF := rfl

theorem fails :
    (before once).read (mean original) = oneF ∧
    (before twice).read (mean original) = twoF ∧
    nf (raised once) = oneF ∧ nf (raised twice) = oneF ∧ oneF ≠ twoF :=
  ⟨b_once,b_twice,a_once,a_twice,by decide⟩

end Matching.Choice
