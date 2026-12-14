import AdvBareWitness

/-! Collapse every row to one step on a three-valued counter.
    An accepted step must reflect the value two. Squaring prevents
    a hot constant from replacing the two supplied by the tail. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

inductive Kind where
  | close
  | guard
  | hit

abbrev Item (D : Type) := Kind × Row D 1

def script (B : Board D) (P : Palette D) : List (Item D) :=
  (.close,kill B) ::
    ((acceptRows B P).map (fun r => (.hit,r)) ++ (guardRows P).map (fun r => (.guard,r)))

def probe : Kind → Wire → Level
  | .close, w => w two
  | .guard, w | .hit, w => w one

def tail : Kind → Wire → Level → Level
  | .hit, w => w
  | .guard, _ | .close, _ => id

def step (k : Kind) (w : Wire) (x : Level) :=
  let a := probe k w
  (a.mul a).mul (tail k w x)

def required : Kind → Wire → Prop
  | .close, w => w two = one
  | .guard, w => w one = one
  | .hit, w => Fix w

theorem square_two (x y : Level) :
    (x.mul x).mul y = two ↔ x = one ∧ y = two := by
  cases x <;> cases y <;> decide

theorem detect {w : Wire} (s : Shape w) (k : Kind) (x : Level) :
    step k w x = two ↔ required k w ∧ x = two := by
  unfold step
  rw [square_two]
  cases k with
  | close | guard => rfl
  | hit =>
    change w one = one ∧ w x = two ↔ Fix w ∧ x = two
    constructor
    · rintro ⟨a,b⟩
      cases s with
      | blank => cases b
      | direct => exact ⟨id_fix,b⟩
      | raised => cases x <;> cases b
      | hot h => exact (h _ a).elim
    · rintro ⟨a,rfl⟩
      exact a

def score (f : Wires D 1) (l : List (Item D)) :=
  l.foldr (fun i x => step i.1 (f i.2) x) two

theorem score_iff {f : Wires D 1} (s : ∀ r, Shape (f r)) (l : List (Item D)) :
    score f l = two ↔ ∀ i ∈ l, required i.1 (f i.2) := by
  induction l with
  | nil => simp [score]
  | cons i l ih =>
    change step i.1 (f i.2) (score f l) = two ↔ _
    rw [detect (s _),ih,List.forall_mem_cons]

theorem passes (s : ∀ r, Shape (f r)) :
    score f (script B P) = two ↔ Pass B (request B) f := by
  rw [score_iff s]
  simp only [script,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    required,acceptRows_iff,guardRows_iff]
  exact ⟨fun ⟨k,h,g⟩ => ⟨fun {_} => h _,fun {_} => g _,k⟩,
    fun a => ⟨a.close,fun _ h => a.yes h,fun _ g => a.no g⟩⟩

end Matching.Adversary.Arena.Code.Pack
