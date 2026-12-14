import ChoiceForce

/-! A single test suffices to recognize a projection in this
interface. Supply a marker at the selected ground input and
constant darkness at all other inputs. -/
namespace Matching.Choice

variable {a b : Ty}

def marker : Spine := fun _ => .var 7

def runDark : (a : Ty) → Obj a → Spine
  | .atom _, u => u
  | .arr b c, e => runDark c (e (constant d b))

inductive Fires : (a : Ty) → Obj a → Prop
  | here (b : Ty) {u : Obj (.atom b.result ⇒ b)}
      (p : Mark 0 7 (runDark b (u marker))) : Fires (.atom b.result ⇒ b) u
  | next (c : Ty) {b : Ty} {v : Obj (c ⇒ b)} (p : Fires b (v (constant d c))) :
      Fires (c ⇒ b) v

theorem run_constant (a : Ty) (s : Spine) : runDark a (constant s a) = s := by
  induction a with
  | atom => rfl
  | arr _ _ _ ih => exact ih

theorem fires {v : Obj a} (p : Projection a v) : Fires a v := by
  induction p with
  | here b =>
    apply Fires.here
    rw [run_constant]; rfl
  | next _ _ ih => exact .next _ ih

theorem transfer_one {v w : Obj a} {s : Spine} (h : Mark 0 7 (runDark a v))
    (q : Flow (Mark 0 7) (fun z => z = s) a v w) : w = constant s a := by
  induction a with
  | atom => exact q h
  | arr c b _ ih =>
    funext x
    exact ih h (q (constant d c) x (dark_constant _ _))

theorem fired {v : Obj a} (p : Fires a v) :
    ∃ s, Projection a s ∧ ∀ w, (∀ Q, Flow (Mark 0 7) Q a v w) → w = s := by
  induction p with
  | here b h =>
    refine ⟨_,.here b,?_⟩
    intro w q
    funext s
    exact transfer_one h (q (fun z => z = s) marker s (fun _ => rfl))
  | next c h ih =>
    obtain ⟨_,p,z⟩ := ih
    refine ⟨_,.next c p,?_⟩
    intro w q
    funext x
    exact z (w x) (fun Q => q Q _ x (dark_constant _ _))

theorem from_test (t : Tm Inputs a) (h : Fires a (eval rigid first t)) :
    Projection a (eval rigid first t) := by
  obtain ⟨s,p,q⟩ := fired h
  refine (q (eval rigid first t) ?_).symm ▸ p
  intro Q
  apply through
  intro b j
  cases j with
  | vz =>
    intro k k' r n n' u
    exact r (fun x => n (fun _ => x)) (fun y => n' (fun _ => y))
      (fun x y v => u _ _ (fun _ _ _ => v))
  | vs j =>
    cases j with
    | vz => exact fun _ _ _ h => nomatch h
    | vs j =>
      cases j with
      | vz => exact fun _ _ _ h => nomatch h
      | vs j => cases j

end Matching.Choice
