import ScanLimitLegal

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}

/-- Store the list of values together with a membership predicate on
columns. The two components allow another arrow step at run time. -/
def Describes (w : Tab (Point k)) (c : Tab C) (s : Seed C k) (a : Ty) (t : Data) :=
  t.left = (c.atTy a).tag ∧
  ∀ x, yesAt t.right ((w.fn (c.atTy a)).enc x) = true ↔ Holds s a x

def call (w f r x : Data) := build w fun j => get (get f (get r j)) (get x j)

def action (w act t u f : Data) :=
  every (maps w w) fun r => !(yesAt act r) ||
    every (maps w t.left) fun x => !(yesAt t.right x) || yesAt u.right (call w f r x)

def arrow (w act t u : Data) :=
  let fs := maps t.left u.left
  Data.pair fs (build (maps w fs) fun f => Data.bit (action w act t u f))

theorem call_tag (w : Tab (Point k)) (c : Tab C) (f : Point k → V C (a ⇒ b))
    (r : Move k) (x : Point k → V C a) :
    call w.tag ((w.fn (c.atTy (a ⇒ b))).enc f) ((w.fn w).enc r)
      ((w.fn (c.atTy a)).enc x) = (w.fn (c.atTy b)).enc (fun j => f (r j) (x j)) := by
  apply build_fn
  intro j
  rw [get_fn,get_fn,get_fn,get_app]

theorem action_tag {w : Tab (Point k)} {c : Tab C} {s : Seed C k} {t u : Data}
    (l : Describes w c s a t) (h : Describes w c s b u)
    (f : Point k → V C (a ⇒ b)) :
    action w.tag (mark w s) t u ((w.fn (c.atTy (a ⇒ b))).enc f) = true ↔ Holds s (a ⇒ b) f := by
  unfold action mark
  rw [l.1,maps_tag,maps_tag]
  simp only [every_tag,impl,yes_fn,call_tag,l.2,h.2,Holds]

theorem arrow_tag {w : Tab (Point k)} {c : Tab C} {s : Seed C k} {t u : Data}
    (l : Describes w c s a t) (h : Describes w c s b u) :
    Describes w c s (a ⇒ b) (arrow w.tag (mark w s) t u) := by
  have e : maps t.left u.left = (c.atTy (a ⇒ b)).tag := by
    rw [l.1,h.1,maps_tag]; rfl
  unfold arrow
  dsimp only
  rw [e,maps_tag]
  refine ⟨rfl,?_⟩
  intro f
  let g := action w.tag (mark w s) t u
  change yesAt (build _ (fun z => Data.bit (g z))) _ = true ↔ _
  rw [yesAt,build_tag,read_graph,decide_eq_true_eq,← action_tag l h f]
  change Data.bit (g _) = Data.yes ↔ g _ = true
  cases g ((w.fn (c.atTy (a ⇒ b))).enc f) <;> simp [Data.bit,Data.yes]

end Matching.Scan.Limit
