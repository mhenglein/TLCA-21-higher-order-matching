import StretchShorten

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility

abbrev Multi (i r : Nat) := G i r ⇒ O i
abbrev Signal (i r m : Nat) := Iter (Multi i r) (O i) m

def pour {a b : Ty} : {m : Nat} → Obj (Iter a b m) → Vec m (Obj a) → Obj b
  | 0, f, _ => f
  | _+1, f, x => pour (f (x 0)) (fun j => x j.succ)

def gather {a b : Ty} : {m : Nat} → (Vec m (Obj a) → Obj b) → Obj (Iter a b m)
  | 0, g => g Fin.elim0
  | _+1, g => fun x => gather (fun v => g (Fin.cases x v))

abbrev Tuple (r : Nat) := Vec r Spine
abbrev Test (r : Nat) := Tuple r → Spine
abbrev Calls (i r m : Nat) := Vec m (Obj (Multi i r))

variable {i r m : Nat} {a b : Ty} {Γ Δ : Ctx}

theorem same_empty {X : Type} (v : Vec 0 X) : v = Fin.elim0 :=
  funext (fun j => Fin.elim0 j)

theorem same_cons {X : Type} (v : Vec (m+1) X) : Fin.cases (v 0) (fun j => v j.succ) = v := by
  funext j
  cases j using Fin.cases <;> rfl

theorem poured (g : Vec m (Obj a) → Obj b) (x : Vec m (Obj a)) :
    pour (a := a) (b := b) (gather g) x = g x := by
  induction m with
  | zero => exact congrArg g (same_empty _).symm
  | succ m ih => rw [pour,gather,ih,same_cons]

theorem vector_ext {f g : Obj (Iter a b m)} (p : ∀ x : Vec m (Obj a),
    pour (a := a) (b := b) f x = pour (a := a) (b := b) g x) : f = g := by
  induction m with
  | zero => exact p Fin.elim0
  | succ m ih =>
    funext x
    exact ih (fun v => p (Fin.cases (motive := fun _ => Obj a) x v))

def play (y : Obj (Signal i r m)) : Calls i r m → Spine :=
  pour (a := Multi i r) (b := O i) y

def runG (v : Obj (G i r)) : Test r := pour (a := O i) (b := O i) v

def mkG (i : Nat) (g : Test r) : Obj (G i r) :=
  gather (a := O i) (b := O i) g

theorem run_mk (i : Nat) (g : Test r) (x : Tuple r) :
    runG (i := i) (mkG i g) x = g x :=
  poured (a := O i) (b := O i) g x

def obsGate (i : Nat) (y : Obj (Signal i r m)) : Test r :=
  fun z => play (i := i) (r := r) (m := m) y (fun _ b => runG (i := i) (r := r) b z)

end Matching.StretchOps
